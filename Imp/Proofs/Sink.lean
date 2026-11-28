import Imp.Source.Semantics
import Imp.Compiler.Sink
import Imp.Proofs.Unroll
import Imp.Proofs.Facts

-- Sinking keeps meaning: every
-- run of c is a run of c.sink.

open Arithmetic Boolean Command

theorem Sink.ev_sub (x : String) (e : Arithmetic) (s : State) :
    Subst.ev (Sink.sub x e) s = s.set x (e.eval s) := by
  funext y
  simp only [Subst.ev, Sink.sub, State.set]
  split
  · rfl
  · rfl

theorem Sink.eval_a (x : String) (e f : Arithmetic) (s : State) :
    ((f.sbs (Sink.sub x e)).fold).eval s
      = f.eval (s.set x (e.eval s)) := by
  rw [Arithmetic.fold_eval, Arithmetic.eval_sbs, Sink.ev_sub]

theorem Sink.eval_b (x : String) (e : Arithmetic) (b : Boolean)
    (s : State) :
    ((b.sbs (Sink.sub x e)).simp).eval s
      = b.eval (s.set x (e.eval s)) := by
  rw [Boolean.eval_simp, Boolean.eval_sbs, Sink.ev_sub]

theorem Boolean.eval_set_of_reads (b : Boolean) (x : String) (v : Nat)
    (s : State) (h : b.reads x = false) :
    b.eval (s.set x v) = b.eval s := by
  induction b with
  | tru => rfl
  | fal => rfl
  | eq a c =>
    simp only [Boolean.reads, Bool.or_eq_false_iff] at h
    simp [Boolean.eval, Arithmetic.eval_set_of_reads _ _ _ _ h.1,
      Arithmetic.eval_set_of_reads _ _ _ _ h.2]
  | leq a c =>
    simp only [Boolean.reads, Bool.or_eq_false_iff] at h
    simp [Boolean.eval, Arithmetic.eval_set_of_reads _ _ _ _ h.1,
      Arithmetic.eval_set_of_reads _ _ _ _ h.2]
  | not a ih =>
    simp only [Boolean.reads] at h
    simp [Boolean.eval, ih h]
  | and a c iha ihc =>
    simp only [Boolean.reads, Bool.or_eq_false_iff] at h
    simp [Boolean.eval, iha h.1, ihc h.2]

theorem Command.writes_of_touches {x : String} :
    ∀ {c : Command}, c.touches x = false → c.writes x = false
  | .skip, _ => rfl
  | .assign y a, h => by
    simp only [Command.touches, Bool.or_eq_false_iff] at h
    simp only [Command.writes]
    have := h.1
    simp only [beq_eq_false_iff_ne] at this ⊢
    exact Ne.symm this
  | .seq c1 c2, h => by
    simp only [Command.touches, Bool.or_eq_false_iff] at h
    simp [Command.writes, Command.writes_of_touches h.1,
      Command.writes_of_touches h.2]
  | .ifte b c1 c2, h => by
    simp only [Command.touches, Bool.or_eq_false_iff] at h
    simp [Command.writes, Command.writes_of_touches h.1.2,
      Command.writes_of_touches h.2]
  | .whil b c, h => by
    simp only [Command.touches, Bool.or_eq_false_iff] at h
    simp [Command.writes, Command.writes_of_touches h.2]

-- A command that does not
-- touch x runs the same with
-- any value in x.
theorem Command.exec_untouched {x : String} {c : Command}
    {s t : State} (h : Exec c s t) (hc : c.touches x = false)
    (v : Nat) : Exec c (s.set x v) (t.set x v) := by
  induction h with
  | skip => exact Exec.skip _
  | assign s y a =>
    simp only [Command.touches, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne] at hc
    have e := Exec.assign (s.set x v) y a
    rw [Arithmetic.eval_set_of_reads _ _ _ _ hc.2,
      State.set_swap _ _ _ (Ne.symm hc.1)] at e
    exact e
  | seq _ _ _ _ _ _ _ ih1 ih2 =>
    simp only [Command.touches, Bool.or_eq_false_iff] at hc
    exact Exec.seq _ _ _ _ _ (ih1 hc.1) (ih2 hc.2)
  | ifTrue s _ b _ _ hb _ ih =>
    simp only [Command.touches, Bool.or_eq_false_iff] at hc
    exact Exec.ifTrue _ _ _ _ _
      (by rw [Boolean.eval_set_of_reads _ _ _ _ hc.1.1]; exact hb)
      (ih hc.1.2)
  | ifFalse s _ b _ _ hb _ ih =>
    simp only [Command.touches, Bool.or_eq_false_iff] at hc
    exact Exec.ifFalse _ _ _ _ _
      (by rw [Boolean.eval_set_of_reads _ _ _ _ hc.1.1]; exact hb)
      (ih hc.2)
  | whileFalse s b _ hb =>
    simp only [Command.touches, Bool.or_eq_false_iff] at hc
    exact Exec.whileFalse _ _ _
      (by rw [Boolean.eval_set_of_reads _ _ _ _ hc.1]; exact hb)
  | whileTrue s _ _ b _ hb _ _ ih1 ih2 =>
    have hc' := hc
    simp only [Command.touches, Bool.or_eq_false_iff] at hc'
    exact Exec.whileTrue _ _ _ _ _
      (by rw [Boolean.eval_set_of_reads _ _ _ _ hc'.1]; exact hb)
      (ih1 hc'.2) (ih2 hc)

-- x := e moves past c.
theorem Command.exec_lets {x : String} {e : Arithmetic}
    {c r : Command} (hl : Command.lets x e c = true) {s s' : State}
    (h : Exec (seq (assign x e) (seq c r)) s s') :
    Exec (seq c (seq (assign x e) r)) s s' := by
  simp only [Command.lets, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true] at hl
  obtain ⟨ht, hv⟩ := hl
  cases h with
  | seq _ s1 _ _ _ h1 h2 =>
    cases h1
    cases h2 with
    | seq _ t1 _ _ _ h3 h4 =>
      have h5 := Command.exec_untouched h3 ht (s x)
      rw [State.set_set, State.set_self] at h5
      refine Exec.seq _ _ _ _ _ h5 ?_
      have hw := Command.writes_of_touches ht
      have hx : t1 x = e.eval s := by
        rw [Command.exec_frame h3 x hw]
        simp [State.set]
      have he : e.eval (t1.set x (s x)) = e.eval s :=
        Arithmetic.eval_frame e (fun y hy =>
          Command.exec_frame h5 y (by simpa using hv y hy))
      have h6 := Exec.assign (t1.set x (s x)) x e
      rw [he, State.set_set, ← hx, State.set_self] at h6
      exact Exec.seq _ _ _ _ _ h6 h4

-- The if, sunk or not.
theorem Sink.exec_pick {x : String} {e : Arithmetic} {b : Boolean}
    {p q p' q' : Command}
    (hp : ∀ {s s'}, Exec (seq (assign x e) p) s s' → Exec p' s s')
    (hq : ∀ {s s'}, Exec (seq (assign x e) q) s s' → Exec q' s s')
    {s s' : State}
    (h : Exec (seq (assign x e) (ifte b p q)) s s') :
    Exec (Sink.pick x e b p q p' q') s s' := by
  unfold Sink.pick
  simp only []
  split
  · cases h with
    | seq _ s1 _ _ _ h1 h2 =>
      cases h1
      cases h2 with
      | ifTrue _ _ _ _ _ ht hx =>
        exact Exec.ifTrue _ _ _ _ _
          ((Sink.eval_b x e b s).trans ht)
          (hp (Exec.seq _ _ _ _ _ (Exec.assign _ _ _) hx))
      | ifFalse _ _ _ _ _ hf hy =>
        exact Exec.ifFalse _ _ _ _ _
          ((Sink.eval_b x e b s).trans hf)
          (hq (Exec.seq _ _ _ _ _ (Exec.assign _ _ _) hy))
  · exact h

theorem Command.exec_pushIn (x : String) (e : Arithmetic) :
    ∀ (n : Nat) (c : Command) {s s' : State},
      Exec (seq (assign x e) c) s s' →
      Exec (c.pushIn x e n) s s' := by
  intro n
  induction n with
  | zero => intro c s s' h; exact h
  | succ n ih =>
    intro c s s' h
    cases c with
    | assign y f =>
      simp only [Command.pushIn]
      split
      · rename_i hy
        subst hy
        cases h with
        | seq _ s1 _ _ _ h1 h2 =>
          cases h1
          cases h2
          rw [State.set_set, ← Sink.eval_a]
          exact Exec.assign _ _ _
      · exact h
    | seq c1 r =>
      cases c1 with
      | assign y f =>
        simp only [Command.pushIn]
        split
        · rename_i hy
          subst hy
          cases h with
          | seq _ s1 _ _ _ h1 h2 =>
            cases h1
            cases h2 with
            | seq _ s2 _ _ _ h3 h4 =>
              cases h3
              rw [State.set_set, ← Sink.eval_a] at h4
              exact Exec.seq _ _ _ _ _ (Exec.assign _ _ _) h4
        · split
          · rename_i hy hr
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
            cases h with
            | seq _ s1 _ _ _ h1 h2 =>
              cases h1
              cases h2 with
              | seq _ s2 _ _ _ h3 h4 =>
                cases h3
                refine Exec.seq _ _ _ _ _ (Exec.assign _ _ _) (ih r ?_)
                have e1 := Arithmetic.eval_set_of_reads f x
                  (e.eval s) s hr.1
                have e2 := Arithmetic.eval_set_of_reads e y
                  (f.eval s) s hr.2
                rw [e1, State.set_comm _ _ _ (Ne.symm hy)] at h4
                have h5 := Exec.assign (s.set y (f.eval s)) x e
                rw [e2] at h5
                exact Exec.seq _ _ _ _ _ h5 h4
          · exact h
      | ifte b p q =>
        simp only [Command.pushIn]
        split
        · rename_i hl
          have h' := Command.exec_lets hl h
          cases h' with
          | seq _ s1 _ _ _ h1 h2 =>
            exact Exec.seq _ _ _ _ _ h1 (ih r h2)
        · cases h with
          | seq _ s1 _ _ _ h1 h2 =>
            cases h2 with
            | seq _ s2 _ _ _ h3 h4 =>
              exact Exec.seq _ _ _ _ _
                (Sink.exec_pick (ih p) (ih q)
                  (Exec.seq _ _ _ _ _ h1 h3)) h4
      | whil b c =>
        simp only [Command.pushIn]
        split
        · rename_i hl
          have h' := Command.exec_lets hl h
          cases h' with
          | seq _ s1 _ _ _ h1 h2 =>
            exact Exec.seq _ _ _ _ _ h1 (ih r h2)
        · exact h
      | skip => exact h
      | seq => exact h
    | ifte b p q =>
      simp only [Command.pushIn]
      exact Sink.exec_pick (ih p) (ih q) h
    | skip => exact h
    | whil => exact h

theorem Command.exec_sinkSeq {c1 c2 : Command} {s s' : State}
    (h : Exec (seq c1 c2) s s') : Exec (sinkSeq c1 c2) s s' := by
  unfold Command.sinkSeq
  split
  · exact Command.exec_pushIn _ _ _ _ h
  · exact Command.exec_pushIn _ _ _ _ h
  · simp only []
    split
    · exact Command.exec_pushIn _ _ _ _ h
    · exact h
  · exact h

-- Every run of c is a run of
-- c.sink.
theorem Command.exec_sink {c : Command} {s s' : State}
    (h : Exec c s s') : Exec c.sink s s' := by
  induction h with
  | skip => exact Exec.skip _
  | assign => exact Exec.assign _ _ _
  | seq _ _ _ _ _ _ _ ih1 ih2 =>
    exact Command.exec_sinkSeq (Exec.seq _ _ _ _ _ ih1 ih2)
  | ifTrue _ _ _ _ _ hb _ ih =>
    exact Exec.ifTrue _ _ _ _ _ hb ih
  | ifFalse _ _ _ _ _ hb _ ih =>
    exact Exec.ifFalse _ _ _ _ _ hb ih
  | whileFalse _ _ _ hb =>
    exact Exec.whileFalse _ _ _ hb
  | whileTrue _ _ _ b c hb _ _ ih1 ih2 =>
    simp only [Command.sink] at ih2 ⊢
    exact Exec.whileTrue _ _ _ _ _ hb ih1 ih2
