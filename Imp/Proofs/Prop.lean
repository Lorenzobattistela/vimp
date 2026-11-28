import Imp.Source.Semantics
import Imp.Compiler.Prop
import Imp.Proofs.Peel

-- Constant propagation without
-- peeling keeps meaning: every
-- run of c is a run of
-- c.kprop.

-- Every pair in L holds in s.
def Known.Holds (L : Known) (s : State) : Prop :=
    ∀ p, p ∈ L → s p.1 = p.2

theorem Known.lookup_mem {L : Known} {y : String} {n : Nat}
    (h : L.lookup y = some n) : (y, n) ∈ L := by
  induction L with
  | nil => simp [List.lookup] at h
  | cons p L ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at h
    split at h
    · rename_i hy
      have : y = a := by simpa using hy
      subst this
      simp at h
      subst h
      simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem Known.agree {L : Known} {s : State}
    (h : L.Holds s) : L.get.Agree s := by
  intro x n hx
  exact h (x, n) (Known.lookup_mem hx)

theorem Known.holds_filter {L : Known} {s : State}
    (f : String × Nat → Bool) (h : L.Holds s) :
    Known.Holds (L.filter f) s := by
  intro p hp
  exact h p (List.mem_filter.mp hp).1

theorem Known.holds_set {L : Known} {s : State}
    (h : L.Holds s) (x : String) (v : Option Nat) (n : Nat)
    (hv : ∀ m, v = some m → n = m) :
    (L.set x v).Holds (s.set x n) := by
  have hf : Known.Holds (L.filter (fun p => p.1 != x))
      (s.set x n) := by
    intro p hp
    have hm := List.mem_filter.mp hp
    have hne : p.1 ≠ x := by simpa using hm.2
    simp only [State.set, hne, ite_false]
    exact h p hm.1
  cases v with
  | none => exact hf
  | some m =>
    intro p hp
    simp only [Known.set, List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp
      simp [State.set, hv m rfl]
    · exact hf p hp

theorem Known.holds_merge {L1 L2 : Known} {s : State}
    (h : L1.Holds s ∨ L2.Holds s) :
    (L1.merge L2).Holds s := by
  intro p hp
  have hm := List.mem_filter.mp hp
  rcases h with h | h
  · exact h p hm.1
  · exact h p (by simpa using hm.2)

-- What L.kill c knows survives
-- a run of c.
theorem Known.holds_kill_exec {L : Known} {c : Command}
    {s s' : State} (hs : (L.kill c).Holds s)
    (h : Exec c s s') : (L.kill c).Holds s' := by
  intro p hp
  have hm := List.mem_filter.mp hp
  have hw : c.writes p.1 = false := by simpa using hm.2
  rw [Command.exec_frame h p.1 hw]
  exact hs p hp

-- Propagation keeps every run.
theorem Command.exec_prop (o : Bool) (c : Command) :
    ∀ (L : Known) {s s' : State}, Exec c s s' → L.Holds s →
      Exec (c.prop o L).1 s s' ∧ (c.prop o L).2.Holds s' := by
  induction c with
  | skip =>
    intro L s s' h hL
    cases h
    exact ⟨Exec.skip _, hL⟩
  | assign x a =>
    intro L s s' h hL
    cases h
    simp only [Command.prop]
    have hv : ((a.subst L.get).fold).eval s = a.eval s := by
      rw [Arithmetic.fold_eval, Arithmetic.eval_subst (Known.agree hL)]
    refine ⟨?_, ?_⟩
    · have h := Exec.assign s x ((a.subst L.get).fold)
      rw [hv] at h
      exact h
    · apply Known.holds_set hL
      intro m hm
      rw [← hv]
      exact Arithmetic.val?_eval hm s
  | seq c1 c2 ih1 ih2 =>
    intro L s s' h hL
    cases h with
    | seq _ s1 _ _ _ h1 h2 =>
      have r1 := ih1 L h1 hL
      have r2 := ih2 _ h2 r1.2
      exact ⟨Exec.seq _ _ _ _ _ r1.1 r2.1, r2.2⟩
  | ifte b c1 c2 ih1 ih2 =>
    intro L s s' h hL
    have hb := Boolean.eval_subst_simp (Known.agree hL) b
    simp only [Command.prop]
    split
    · rename_i heq
      rw [heq] at hb
      cases h with
      | ifTrue _ _ _ _ _ _ h1 => exact ih1 L h1 hL
      | ifFalse _ _ _ _ _ hf _ =>
        simp [Boolean.eval] at hb
        simp_all
    · rename_i heq
      rw [heq] at hb
      cases h with
      | ifTrue _ _ _ _ _ ht _ =>
        simp [Boolean.eval] at hb
        simp_all
      | ifFalse _ _ _ _ _ _ h2 => exact ih2 L h2 hL
    · cases h with
      | ifTrue _ _ _ _ _ ht h1 =>
        have r := ih1 L h1 hL
        exact ⟨Exec.ifTrue _ _ _ _ _ (hb.trans ht) r.1,
          Known.holds_merge (Or.inl r.2)⟩
      | ifFalse _ _ _ _ _ hf h2 =>
        have r := ih2 L h2 hL
        exact ⟨Exec.ifFalse _ _ _ _ _ (hb.trans hf) r.1,
          Known.holds_merge (Or.inr r.2)⟩
  | whil b c ih =>
    intro L s s' h hL
    have hloop : ∀ {s s' : State}, Exec (.whil b c) s s' →
        (L.kill c).Holds s →
        Exec (.whil ((b.subst (L.kill c).get).simp)
          (c.prop o (L.kill c)).1) s s' ∧ (L.kill c).Holds s' := by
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
        exact ⟨Exec.whileFalse _ _ _
          ((Boolean.eval_subst_simp (Known.agree hK) b).trans hf), hK⟩
      | whileTrue s s1 s2 b' c' ht h1 _ _ ih2 =>
        cases hw
        intro hK
        have r := ih2 rfl (Known.holds_kill_exec hK h1)
        exact ⟨Exec.whileTrue _ _ _ _ _
          ((Boolean.eval_subst_simp (Known.agree hK) b).trans ht)
          (ih _ h1 hK).1 r.1, r.2⟩
    simp only [Command.prop]
    split
    · rename_i heq
      have hb := Boolean.eval_subst_simp (Known.agree hL) b
      rw [heq] at hb
      cases h with
      | whileFalse => exact ⟨Exec.skip _, hL⟩
      | whileTrue _ _ _ _ _ ht _ _ =>
        simp [Boolean.eval] at hb
        simp_all
    · have hK := Known.holds_filter (fun p => !c.writes p.1) hL
      split
      · have hb := Boolean.eval_subst_simp (Known.agree hL) b
        split
        · rename_i hf0
          cases h with
          | whileFalse _ _ _ hf =>
            exact ⟨Exec.ifFalse _ _ _ _ _ (hb.trans hf)
              (Exec.skip _), hK⟩
          | whileTrue _ s1 _ _ _ ht h1 h2 =>
            have r := ih L h1 hL
            have hb1 := Boolean.eval_subst_simp (Known.agree r.2) b
            rw [hf0] at hb1
            cases h2 with
            | whileFalse =>
              exact ⟨Exec.ifTrue _ _ _ _ _ (hb.trans ht) r.1,
                Known.holds_kill_exec hK h1⟩
            | whileTrue _ _ _ _ _ ht2 _ _ =>
              simp [Boolean.eval] at hb1
              simp_all
        · split
          · exact hloop h hK
          · cases h with
            | whileFalse _ _ _ hf =>
              exact ⟨Exec.ifFalse _ _ _ _ _ (hb.trans hf)
                (Exec.skip _), hK⟩
            | whileTrue _ s1 _ _ _ ht h1 h2 =>
              have r := hloop h2 (Known.holds_kill_exec hK h1)
              exact ⟨Exec.ifTrue _ _ _ _ _ (hb.trans ht)
                (Exec.seq _ _ _ _ _ (ih L h1 hL).1 r.1), r.2⟩
      · exact hloop h hK

-- Every run of c is a run of
-- c.kprop.
theorem Command.exec_kprop {c : Command} {s s' : State}
    (h : Exec c s s') : Exec c.kprop s s' :=
  (Command.exec_prop false c [] h (by intro p hp; simp at hp)).1

-- Every run of c is a run of
-- c.kprop1.
theorem Command.exec_kprop1 {c : Command} {s s' : State}
    (h : Exec c s s') : Exec c.kprop1 s s' :=
  (Command.exec_prop true c [] h (by intro p hp; simp at hp)).1
