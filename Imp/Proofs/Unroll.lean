import Imp.Source.Semantics
import Imp.Compiler.Unroll
import Imp.Proofs.Split
import Imp.Proofs.Close
import Imp.Proofs.Lin
import Imp.Proofs.Sched

-- Loop unrolling keeps meaning:
-- every run of c is a run of
-- c.unroll.

open Arithmetic Boolean Command

-- The store M describes, over
-- the store s.
def Subst.ev (M : Subst) (s : State) : State :=
    fun y => (M y).eval s

theorem Arithmetic.eval_sbs (M : Subst) (s : State) (a : Arithmetic) :
    (a.sbs M).eval s = a.eval (Subst.ev M s) := by
  induction a <;>
    simp_all [Arithmetic.sbs, Arithmetic.eval, Subst.ev]

theorem Boolean.eval_sbs (M : Subst) (s : State) (b : Boolean) :
    (b.sbs M).eval s = b.eval (Subst.ev M s) := by
  induction b <;>
    simp_all [Boolean.sbs, Boolean.eval, Arithmetic.eval_sbs]

theorem Boolean.eval_norm (s : State) (b : Boolean) :
    b.norm.eval s = b.eval s := by
  induction b <;>
    simp_all [Boolean.norm, Boolean.eval, Arithmetic.norm_eval]

theorem Subst.ev_var (s : State) : Subst.ev Arithmetic.var s = s := by
  funext y; rfl

theorem Binds.get_cons (x : String) (v : Arithmetic) (E : Binds)
    (y : String) :
    Binds.get ((x, v) :: E) y = if y = x then v else E.get y := by
  by_cases h : y = x
  · subst h; simp [Binds.get, List.lookup]
  · have hb : (y == x) = false := by simpa using h
    simp only [Binds.get, List.lookup, hb, h, ite_false]

theorem Asgs.ev_subL : ∀ (L : Asgs) (E : Binds) (s : State),
    Subst.ev (Asgs.subL E L).get s = Asgs.run (Subst.ev E.get s) L
  | [], _, _ => rfl
  | (x, a) :: L, E, s => by
    simp only [Asgs.subL, Asgs.run]
    rw [Asgs.ev_subL L]
    congr 1
    funext y
    simp only [Subst.ev, State.set, Binds.get_cons]
    split
    · rw [Arithmetic.norm_eval, Arithmetic.eval_sbs]
    · rfl

theorem Asgs.ev_vals (L : Asgs) (s : State) :
    Subst.ev (Asgs.vals L) s = Asgs.run s L := by
  unfold Asgs.vals
  rw [Asgs.ev_subL]
  congr 1

theorem Asgs.sub_eval (L : Asgs) (s : State) (y : String) :
    (Asgs.vals L y).eval s = Asgs.run s L y :=
  congrFun (Asgs.ev_vals L s) y

theorem Asgs.run_out (y : String) : ∀ (L : Asgs) (s : State),
    y ∉ L.map Prod.fst → Asgs.run s L y = s y
  | [], _, _ => rfl
  | (x, a) :: L, s, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [Asgs.run]
    rw [Asgs.run_out y L _ h.2]
    simp [State.set, h.1]

-- A body of assignments runs
-- its list.
theorem Command.asgs_run : ∀ (c : Command) {L : Asgs} (s : State),
    c.asgs = some L → Exec c s (Asgs.run s L)
  | .skip, L, s, hL => by
    simp only [Command.asgs, Option.some.injEq] at hL
    subst hL; exact Exec.skip s
  | .assign x a, L, s, hL => by
    simp only [Command.asgs, Option.some.injEq] at hL
    subst hL; exact Exec.assign s x a
  | .seq c1 c2, L, s, hL => by
    simp only [Command.asgs] at hL
    split at hL
    · rename_i l1 l2 h1 h2
      simp only [Option.some.injEq] at hL
      subst hL
      rw [Asgs.run_append]
      exact Exec.seq _ _ _ _ _ (Command.asgs_run c1 s h1)
        (Command.asgs_run c2 _ h2)
    · simp at hL
  | .ifte _ _ _, _, _, hL => by simp [Command.asgs] at hL
  | .whil _ _, _, _, hL => by simp [Command.asgs] at hL

theorem Subst.order_spec (M : Subst) : ∀ (n : Nat) (T : List String)
    {L : Asgs}, Subst.order M n T = some L →
      ∀ p ∈ L, p.2 = M p.1
  | _, [], L, h => by
    simp only [Subst.order, Option.some.injEq] at h
    subst h; simp
  | 0, _ :: _, L, h => by simp [Subst.order] at h
  | n + 1, t :: T, L, h => by
    simp only [Subst.order] at h
    split at h
    · rename_i x _
      split at h
      · rename_i L' hL'
        simp only [Option.some.injEq] at h
        subst h
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · rfl
        · exact Subst.order_spec M n _ hL' p hp
      · simp at h
    · simp at h

-- twice1 runs L two times.
theorem Asgs.twice1_run {L L2 : Asgs} (h : Asgs.twice1 L = some L2)
    (s : State) : Asgs.run s L2 = Asgs.run s (L ++ L) := by
  simp only [Asgs.twice1] at h
  split at h
  · rename_i L2' ho
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hok, hcov⟩ := hc
      have hv := Subst.order_spec _ _ _ ho
      rw [Asgs.run_par L2' [] s s hok (fun _ _ => rfl)]
      funext y
      by_cases hy : y ∈ L2'.map Prod.fst
      · obtain ⟨⟨x, a⟩, hm, rfl⟩ := List.mem_map.1 hy
        have e : a = Asgs.vals (L ++ L) x := hv _ hm
        rw [Asgs.par_mem s s L2' [] hok hm, e]
        exact Asgs.sub_eval (L ++ L) s x
      · rw [Asgs.par_out s s L2' hy]
        have hy' : y ∉ (L ++ L).map Prod.fst := by
          intro hm
          simp only [List.map_append, List.mem_append, or_self] at hm
          simp only [List.all_eq_true, decide_eq_true_eq] at hcov
          exact hy (hcov y hm)
        exact (Asgs.run_out y _ s hy').symm
    · simp at h
  · simp at h

-- A list that passes the check
-- runs like the first one.
theorem Asgs.check_run {L1 L2 : Asgs} (h : Asgs.check L1 L2 = true)
    (s : State) : Asgs.run s L2 = Asgs.run s L1 := by
  simp only [Asgs.check, List.all_eq_true] at h
  funext y
  by_cases hy : y ∈ L1.map Prod.fst ++ L2.map Prod.fst
  · rw [← Asgs.sub_eval L2 s y, ← Asgs.sub_eval L1 s y]
    exact Arithmetic.same_eval s (h y hy)
  · simp only [List.mem_append, not_or] at hy
    rw [Asgs.run_out y L2 s hy.2, Asgs.run_out y L1 s hy.1]

theorem Asgs.sched_run {L L2 : Asgs} (h : Asgs.sched L = some L2)
    (s : State) : Asgs.run s L2 = Asgs.run s L := by
  simp only [Asgs.sched] at h
  split at h
  · split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      exact Asgs.check_run hc s
    · simp at h
  · simp at h

-- twice runs L two times.
theorem Asgs.twice_run {L L2 : Asgs} (h : Asgs.twice L = some L2)
    (s : State) : Asgs.run s L2 = Asgs.run s (L ++ L) := by
  simp only [Asgs.twice] at h
  split at h
  · rename_i L2' h1
    simp only [Option.some.injEq] at h
    subst h
    exact Asgs.twice1_run h1 s
  · exact Asgs.sched_run h s

-- The unrolling, for any test
-- b₂ and body c₂ that do the
-- right thing.
theorem Command.while_unroll {b b2 : Boolean} {c c2 : Command}
    (h1 : ∀ s, b2.eval s = true → b.eval s = true)
    (h2 : ∀ s s1, b2.eval s = true → Exec c s s1 → b.eval s1 = true)
    (h3 : ∀ s s1 s2, Exec c s s1 → Exec c s1 s2 → Exec c2 s s2)
    {s s' : State} (h : Exec (.whil b c) s s') :
    (∃ m, Exec (.whil b2 c2) s m ∧ Exec (.whil b c) m s') ∧
    (∀ s0, Exec c s0 s → b2.eval s0 = true →
      ∃ m, Exec (.whil b2 c2) s0 m ∧ Exec (.whil b c) m s') := by
  generalize hw : Command.whil b c = w at h
  induction h with
  | whileFalse s _ _ hb =>
    cases hw
    refine ⟨⟨s, Exec.whileFalse _ _ _ ?_, Exec.whileFalse _ _ _ hb⟩, ?_⟩
    · cases e : b2.eval s
      · rfl
      · simp [h1 s e] at hb
    · intro s0 hc hb2
      simp [h2 s0 s hb2 hc] at hb
  | whileTrue s s1 s2 _ _ hb hc hrest _ ih =>
    cases hw
    have ih := ih rfl
    refine ⟨?_, ?_⟩
    · cases e : b2.eval s
      · exact ⟨s, Exec.whileFalse _ _ _ e,
          Exec.whileTrue _ _ _ _ _ hb hc hrest⟩
      · exact ih.2 s hc e
    · intro s0 hc0 hb2
      obtain ⟨m, hm1, hm2⟩ := ih.1
      exact ⟨m, Exec.whileTrue _ _ _ _ _ hb2 (h3 _ _ _ hc0 hc) hm1, hm2⟩
  | _ => cases hw

-- What is left after the
-- unrolled loop: at most one
-- run.
theorem Command.while_rest {b b2 : Boolean} {c : Command}
    (h4 : ∀ s s1, b2.eval s = false → Exec c s s1 → b.eval s1 = false)
    {s s' : State} (hb2 : b2.eval s = false)
    (h : Exec (.whil b c) s s') : Exec (.ifte b c .skip) s s' := by
  cases h with
  | whileFalse _ _ _ hb => exact Exec.ifFalse _ _ _ _ _ hb (Exec.skip _)
  | whileTrue _ s1 _ _ _ hb hc hrest =>
    have e := h4 _ _ hb2 hc
    cases hrest with
    | whileFalse => exact Exec.ifTrue _ _ _ _ _ hb hc
    | whileTrue _ _ _ _ _ hb' _ _ => simp [e] at hb'

theorem Command.exec_unroll1 {b b2 : Boolean} {c c2 : Command}
    (hu : Command.unroll1 b c = some (b2, c2))
    {s s' : State} (h : Exec (.whil b c) s s') :
    Exec (.seq (.whil b2 c2) (.ifte b c .skip)) s s' := by
  simp only [Command.unroll1] at hu
  split at hu
  · rename_i L hL
    split at hu
    rotate_left
    · simp at hu
    split at hu
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      have hst := hc.1
      have hb2 : ∀ t, ((b.sbs (Asgs.vals L)).norm.simp).eval t
          = b.eval (Asgs.run t L) := by
        intro t
        rw [Boolean.eval_simp, Boolean.eval_norm, Boolean.eval_sbs,
          Asgs.ev_vals]
      have hdet : ∀ {t t1}, Exec c t t1 → t1 = Asgs.run t L :=
        fun e => Command.asgs_exec c hL e
      have h1 : ∀ t, ((b.sbs (Asgs.vals L)).norm.simp).eval t
          = true → b.eval t = true := by
        intro t ht
        rw [hb2] at ht
        cases e : b.eval t
        · have := Boolean.stays_spec (Command.asgs_run c t hL) b false
            hst e
          simp [this] at ht
        · rfl
      have h2 : ∀ t t1,
          ((b.sbs (Asgs.vals L)).norm.simp).eval t
          = true → Exec c t t1 → b.eval t1 = true := by
        intro t t1 ht hc
        rw [hdet hc, ← hb2]
        exact ht
      have h3 : ∀ t t1 t2, Exec c t t1 → Exec c t1 t2 →
          Exec (c.twice L) t t2 := by
        intro t t1 t2 e1 e2
        unfold Command.twice
        split
        · rename_i L2 hL2
          rw [hdet e2, hdet e1, ← Asgs.run_append,
            ← Asgs.twice_run hL2]
          exact Asgs.exec_cmd t L2
        · exact Exec.seq _ _ _ _ _ e1 e2
      obtain ⟨m, hm1, hm2⟩ := (Command.while_unroll h1 h2 h3 h).1
      refine Exec.seq _ _ _ _ _ hm1 (Command.while_rest ?_
        (Command.exec_while_false hm1) hm2)
      intro t t1 hf hc
      rw [hdet hc, ← hb2]
      exact hf
    · simp at hu
  · simp at hu

-- A guard on code that runs
-- like while b do c.
theorem Command.exec_guard {b : Boolean} {c0 c : Command}
    {s s' : State} (hw : Exec (.whil b c0) s s')
    (h : Exec c s s') : Exec (Command.guard b c) s s' := by
  unfold Command.guard
  split
  · exact h
  · cases e : b.eval s
    · cases hw with
      | whileFalse => exact Exec.ifFalse _ _ _ _ _ e (Exec.skip _)
      | whileTrue _ _ _ _ _ ht _ _ => simp [e] at ht
    · exact Exec.ifTrue _ _ _ _ _ e h

theorem Command.exec_unrollLoop (g : Bool) (n : Nat) :
    ∀ {b : Boolean} {c : Command} {s s' : State},
      Exec (.whil b c) s s' →
      Exec (Command.unrollLoop g n b c) s s' := by
  induction n with
  | zero => intro b c s s' h; exact h
  | succ n ih =>
    intro b c s s' h
    simp only [Command.unrollLoop]
    split
    · rename_i b2 c2 hu
      cases Command.exec_unroll1 hu h with
      | seq _ m _ _ _ e1 e2 =>
        refine Exec.seq _ _ _ _ _ ?_ e2
        split
        · exact Command.exec_guard e1 (ih e1)
        · exact ih e1
    · exact h

-- Every run of c is a run of
-- c.unrollAt l.
theorem Command.exec_unrollAt (c : Command) :
    ∀ (l : Nat) {s s' : State}, Exec c s s' →
      Exec (c.unrollAt l) s s' := by
  induction c with
  | seq c1 c2 ih1 ih2 =>
    intro l s s' h
    cases h with
    | seq _ s1 _ _ _ h1 h2 =>
      exact Exec.seq _ _ _ _ _ (ih1 l h1) (ih2 l h2)
  | ifte b c1 c2 ih1 ih2 =>
    intro l s s' h
    cases h with
    | ifTrue _ _ _ _ _ ht hx =>
      exact Exec.ifTrue _ _ _ _ _ ht (ih1 l hx)
    | ifFalse _ _ _ _ _ hf hy =>
      exact Exec.ifFalse _ _ _ _ _ hf (ih2 l hy)
  | whil b c ih =>
    intro l s s' h
    simp only [Command.unrollAt]
    have e := Command.exec_while_body (ih (l + 1)) h
    repeat' split
    all_goals exact Command.exec_unrollLoop _ _ e
  | skip => intro l s s' h; exact h
  | assign => intro l s s' h; exact h

-- Every run of c is a run of
-- c.unroll.
theorem Command.exec_unroll (c : Command) :
    ∀ {s s' : State}, Exec c s s' → Exec c.unroll s s' :=
  fun h => Command.exec_unrollAt c 0 h
