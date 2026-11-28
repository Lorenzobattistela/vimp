import Imp.Source.Semantics
import Imp.Compiler.Split
import Imp.Proofs.Facts

-- Loop splitting keeps meaning:
-- every run of c is a run of
-- c.split.

theorem Arithmetic.grows_eval {x : String} (s : State) :
    ∀ {a : Arithmetic}, a.grows x = true → s x ≤ a.eval s
  | .var y, h => by
    simp only [Arithmetic.grows, beq_iff_eq] at h
    subst h; exact Nat.le_refl _
  | .add a b, h => by
    simp only [Arithmetic.grows, Bool.or_eq_true] at h
    simp only [Arithmetic.eval]
    rcases h with h | h
    · have := Arithmetic.grows_eval s h; omega
    · have := Arithmetic.grows_eval s h; omega
  | .mul a (.num k), h => by
    simp only [Arithmetic.grows, Bool.and_eq_true, bne_iff_ne,
      ne_eq] at h
    have h1 := Arithmetic.grows_eval s h.2
    simp only [Arithmetic.eval]
    have : a.eval s ≤ a.eval s * k :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h.1)
    omega
  | .num _, h => by simp [Arithmetic.grows] at h
  | .sub _ _, h => by simp [Arithmetic.grows] at h
  | .mul _ (.var _), h => by simp [Arithmetic.grows] at h
  | .mul _ (.add _ _), h => by simp [Arithmetic.grows] at h
  | .mul _ (.sub _ _), h => by simp [Arithmetic.grows] at h
  | .mul _ (.mul _ _), h => by simp [Arithmetic.grows] at h

theorem Arithmetic.shrinks_eval {x : String} (s : State) :
    ∀ {a : Arithmetic}, a.shrinks x = true → a.eval s ≤ s x
  | .var y, h => by
    simp only [Arithmetic.shrinks, beq_iff_eq] at h
    subst h; exact Nat.le_refl _
  | .sub a b, h => by
    simp only [Arithmetic.shrinks] at h
    have := Arithmetic.shrinks_eval s h
    simp only [Arithmetic.eval]
    omega
  | .num _, h => by simp [Arithmetic.shrinks] at h
  | .add _ _, h => by simp [Arithmetic.shrinks] at h
  | .mul _ _, h => by simp [Arithmetic.shrinks] at h

-- x only grows in a run of c.
theorem Command.up_spec {x : String} {c : Command} {s s' : State}
    (h : Exec c s s') (hu : c.up x = true) : s x ≤ s' x := by
  induction h with
  | skip => exact Nat.le_refl _
  | assign s y a =>
    simp only [Command.up, Bool.or_eq_true, bne_iff_ne, ne_eq] at hu
    by_cases hxy : x = y
    · subst hxy
      have := Arithmetic.grows_eval s (hu.resolve_left (by simp))
      simp [State.set, this]
    · simp [State.set, hxy]
  | seq _ _ _ _ _ _ _ ih1 ih2 =>
    simp only [Command.up, Bool.and_eq_true] at hu
    exact Nat.le_trans (ih1 hu.1) (ih2 hu.2)
  | ifTrue _ _ _ _ _ _ _ ih =>
    simp only [Command.up, Bool.and_eq_true] at hu
    exact ih hu.1
  | ifFalse _ _ _ _ _ _ _ ih =>
    simp only [Command.up, Bool.and_eq_true] at hu
    exact ih hu.2
  | whileFalse => exact Nat.le_refl _
  | whileTrue _ _ _ _ _ _ _ _ ih1 ih2 =>
    exact Nat.le_trans (ih1 hu) (ih2 hu)

-- x only shrinks in a run of c.
theorem Command.down_spec {x : String} {c : Command} {s s' : State}
    (h : Exec c s s') (hd : c.down x = true) : s' x ≤ s x := by
  induction h with
  | skip => exact Nat.le_refl _
  | assign s y a =>
    simp only [Command.down, Bool.or_eq_true, bne_iff_ne, ne_eq] at hd
    by_cases hxy : x = y
    · subst hxy
      have := Arithmetic.shrinks_eval s (hd.resolve_left (by simp))
      simp [State.set, this]
    · simp [State.set, hxy]
  | seq _ _ _ _ _ _ _ ih1 ih2 =>
    simp only [Command.down, Bool.and_eq_true] at hd
    exact Nat.le_trans (ih2 hd.2) (ih1 hd.1)
  | ifTrue _ _ _ _ _ _ _ ih =>
    simp only [Command.down, Bool.and_eq_true] at hd
    exact ih hd.1
  | ifFalse _ _ _ _ _ _ _ ih =>
    simp only [Command.down, Bool.and_eq_true] at hd
    exact ih hd.2
  | whileFalse => exact Nat.le_refl _
  | whileTrue _ _ _ _ _ _ _ _ ih1 ih2 =>
    exact Nat.le_trans (ih2 hd) (ih1 hd)

-- mono means what it says.
theorem Arithmetic.mono_spec {c : Command} {s s' : State}
    (h : Exec c s s') (a : Arithmetic) :
    (a.mono c true = true → a.eval s ≤ a.eval s') ∧
    (a.mono c false = true → a.eval s' ≤ a.eval s) := by
  induction a with
  | num n => simp [Arithmetic.eval]
  | var x =>
    simp only [Arithmetic.mono, Arithmetic.eval, ite_true,
      Bool.false_eq_true, ite_false]
    exact ⟨Command.up_spec h, Command.down_spec h⟩
  | add a b iha ihb =>
    simp only [Arithmetic.mono, Bool.and_eq_true, Arithmetic.eval]
    exact ⟨fun hm => Nat.add_le_add (iha.1 hm.1) (ihb.1 hm.2),
      fun hm => Nat.add_le_add (iha.2 hm.1) (ihb.2 hm.2)⟩
  | mul a b iha ihb =>
    simp only [Arithmetic.mono, Bool.and_eq_true, Arithmetic.eval]
    exact ⟨fun hm => Nat.mul_le_mul (iha.1 hm.1) (ihb.1 hm.2),
      fun hm => Nat.mul_le_mul (iha.2 hm.1) (ihb.2 hm.2)⟩
  | sub a b iha ihb =>
    simp only [Arithmetic.mono, Bool.and_eq_true, Arithmetic.eval,
      Bool.not_true, Bool.not_false]
    exact ⟨fun hm => by
        have := iha.1 hm.1; have := ihb.2 hm.2; omega,
      fun hm => by
        have := iha.2 hm.1; have := ihb.1 hm.2; omega⟩

-- stays means what it says.
theorem Boolean.stays_spec {c : Command} {s s' : State}
    (h : Exec c s s') (b : Boolean) :
    ∀ v : Bool, b.stays c v = true → b.eval s = v →
      b.eval s' = v := by
  induction b with
  | tru => intro v _ hv; exact hv
  | fal => intro v _ hv; exact hv
  | eq a b =>
    intro v hs hv
    simp only [Boolean.stays, Bool.and_eq_true] at hs
    have ha := Arithmetic.mono_spec h a
    have hb := Arithmetic.mono_spec h b
    have e1 : a.eval s' = a.eval s :=
      Nat.le_antisymm (ha.2 hs.1.1.2) (ha.1 hs.1.1.1)
    have e2 : b.eval s' = b.eval s :=
      Nat.le_antisymm (hb.2 hs.2) (hb.1 hs.1.2)
    simp only [Boolean.eval] at hv ⊢
    rw [e1, e2]
    exact hv
  | leq a b =>
    intro v hs hv
    have ha := Arithmetic.mono_spec h a
    have hb := Arithmetic.mono_spec h b
    cases v
    · simp only [Boolean.stays, Bool.and_eq_true, Bool.not_false] at hs
      have h1 := ha.1 hs.1
      have h2 := hb.2 hs.2
      simp only [Boolean.eval, decide_eq_false_iff_not] at hv ⊢
      omega
    · simp only [Boolean.stays, Bool.and_eq_true, Bool.not_true] at hs
      have h1 := ha.2 hs.1
      have h2 := hb.1 hs.2
      simp only [Boolean.eval, decide_eq_true_eq] at hv ⊢
      omega
  | not b ih =>
    intro v hs hv
    simp only [Boolean.stays] at hs
    have := ih (!v) hs
    cases hb : b.eval s <;> cases v <;>
      simp_all [Boolean.eval]
  | and a b iha ihb =>
    intro v hs hv
    simp only [Boolean.stays, Bool.and_eq_true] at hs
    have h1 := iha v hs.1
    have h2 := ihb v hs.2
    cases v
    · simp only [Boolean.eval, Bool.and_eq_false_iff] at hv ⊢
      rcases hv with hv | hv
      · exact Or.inl (h1 hv)
      · exact Or.inr (h2 hv)
    · simp only [Boolean.eval, Bool.and_eq_true] at hv ⊢
      exact ⟨h1 hv.1, h2 hv.2⟩

-- A good cut of c: c runs as p
-- where t is true, as q where
-- t is false.
def Cut.Good (c : Command) (r : Boolean × Command × Command) : Prop :=
    ∀ {s s' : State}, Exec c s s' →
      (r.1.eval s = true → Exec r.2.1 s s') ∧
      (r.1.eval s = false → Exec r.2.2 s s')

theorem Command.cuts_good (c : Command) :
    ∀ r ∈ c.cuts, Cut.Good c r := by
  induction c with
  | ifte b x y =>
    intro r hr
    simp only [Command.cuts, List.mem_singleton] at hr
    subst hr
    intro s s' h
    cases h with
    | ifTrue _ _ _ _ _ ht hx =>
      exact ⟨fun _ => hx, fun hf => by simp_all⟩
    | ifFalse _ _ _ _ _ hf hy =>
      exact ⟨fun ht => by simp_all, fun _ => hy⟩
  | seq c r ihc ihr =>
    intro t ht
    simp only [Command.cuts, List.mem_append, List.mem_map,
      List.mem_filter] at ht
    rcases ht with ⟨u, hu, rfl⟩ | ⟨u, ⟨hu, hw⟩, rfl⟩
    · intro s s' h
      cases h with
      | seq _ s1 _ _ _ h1 h2 =>
        have g := ihc u hu h1
        exact ⟨fun ht => Exec.seq _ _ _ _ _ (g.1 ht) h2,
          fun hf => Exec.seq _ _ _ _ _ (g.2 hf) h2⟩
    · intro s s' h
      cases h with
      | seq _ s1 _ _ _ h1 h2 =>
        have g := ihr u hu h2
        simp only [List.all_eq_true, Bool.not_eq_eq_eq_not,
          Bool.not_true] at hw
        have e : u.1.eval s1 = u.1.eval s :=
          Boolean.eval_frame u.1
            (fun y hy => Command.exec_frame h1 y (hw y hy))
        exact ⟨fun ht => Exec.seq _ _ _ _ _ h1 (g.1 (e.trans ht)),
          fun hf => Exec.seq _ _ _ _ _ h1 (g.2 (e.trans hf))⟩
  | skip => intro r hr; simp [Command.cuts] at hr
  | assign => intro r hr; simp [Command.cuts] at hr
  | whil => intro r hr; simp [Command.cuts] at hr

theorem Command.pick_good {c : Command} :
    ∀ {L : List (Boolean × Command × Command)}
      {r : Boolean × Command × Command},
      (∀ u ∈ L, Cut.Good c u) → Command.pick L = some r →
      Cut.Good c r ∧ r.1.stays r.2.2 false = true := by
  intro L
  induction L with
  | nil => intro r _ h; simp [Command.pick] at h
  | cons u L ih =>
    intro r hL h
    obtain ⟨b, p, q⟩ := u
    have hu : Cut.Good c (b, p, q) := hL _ List.mem_cons_self
    simp only [Command.pick] at h
    split at h
    · rename_i hs
      cases h
      exact ⟨hu, hs⟩
    · split at h
      · rename_i hs
        cases h
        refine ⟨?_, by simpa [Boolean.stays] using hs⟩
        intro s s' he
        have g := hu he
        simp only [Boolean.eval] at g ⊢
        constructor
        · intro ht
          cases hb : b.eval s <;> simp_all
        · intro hf
          cases hb : b.eval s <;> simp_all
      · exact ih (fun w hw => hL w (List.mem_cons_of_mem _ hw)) h

-- A loop entered with t false,
-- t staying false: every pass
-- runs q, so it is a loop of
-- any q' that covers q there.
theorem Command.while_false_inv {b t : Boolean} {c q q' : Command}
    (hg : Cut.Good c (t, p, q))
    (hst : t.stays q false = true)
    (hq : ∀ {s s'}, t.eval s = false → Exec q s s' → Exec q' s s')
    {s s' : State} (hf : t.eval s = false)
    (h : Exec (.whil b c) s s') : Exec (.whil b q') s s' := by
  generalize hw : Command.whil b c = w at h
  induction h with
  | whileFalse _ _ _ hb => cases hw; exact Exec.whileFalse _ _ _ hb
  | whileTrue s1 s2 s3 _ _ hb h1 _ _ ih2 =>
    cases hw
    have hq1 := (hg h1).2 hf
    exact Exec.whileTrue _ _ _ _ _ hb (hq hf hq1)
      (ih2 (Boolean.stays_spec hq1 t false hst hf) rfl)
  | _ => cases hw

-- The split itself.
theorem Command.while_split {b t : Boolean} {c p q q' : Command}
    (hg : Cut.Good c (t, p, q))
    (hst : t.stays q false = true)
    (hq : ∀ {s s'}, t.eval s = false → Exec q s s' → Exec q' s s')
    {s s' : State} (h : Exec (.whil b c) s s') :
    ∃ m, Exec (.whil (.and b t) p) s m ∧ Exec (.whil b q') m s' := by
  generalize hw : Command.whil b c = w at h
  induction h with
  | whileFalse s _ _ hb =>
    cases hw
    exact ⟨s, Exec.whileFalse _ _ _ (by simp [Boolean.eval, hb]),
      Exec.whileFalse _ _ _ hb⟩
  | whileTrue s1 s2 s3 _ _ hb h1 h2 _ ih2 =>
    cases hw
    cases ht : t.eval s1
    · refine ⟨s1, Exec.whileFalse _ _ _
        (by simp [Boolean.eval, ht]), ?_⟩
      have hq1 := (hg h1).2 ht
      exact Exec.whileTrue _ _ _ _ _ hb (hq ht hq1)
        (Command.while_false_inv hg hst hq
          (Boolean.stays_spec hq1 t false hst ht) h2)
    · obtain ⟨m, hm1, hm2⟩ := ih2 rfl
      exact ⟨m, Exec.whileTrue _ _ _ _ _
        (by simp [Boolean.eval, hb, ht]) ((hg h1).1 ht) hm1, hm2⟩
  | _ => cases hw

-- t not written by c: every
-- pass runs p (t true) or
-- every pass runs q.
theorem Command.while_unswitch {b t : Boolean} {c p q : Command}
    (hg : Cut.Good c (t, p, q))
    (hw : ∀ y ∈ t.vars, c.writes y = false)
    {s s' : State} (h : Exec (.whil b c) s s') :
    (t.eval s = true → Exec (.whil b p) s s') ∧
    (t.eval s = false → Exec (.whil b q) s s') := by
  generalize hw' : Command.whil b c = w at h
  induction h with
  | whileFalse _ _ _ hb =>
    cases hw'
    exact ⟨fun _ => Exec.whileFalse _ _ _ hb,
      fun _ => Exec.whileFalse _ _ _ hb⟩
  | whileTrue s1 s2 s3 _ _ hb h1 _ _ ih2 =>
    cases hw'
    have e : t.eval s2 = t.eval s1 :=
      Boolean.eval_frame t (fun y hy => Command.exec_frame h1 y (hw y hy))
    have ih := ih2 rfl
    exact ⟨fun ht => Exec.whileTrue _ _ _ _ _ hb ((hg h1).1 ht)
        (ih.1 (e.trans ht)),
      fun hf => Exec.whileTrue _ _ _ _ _ hb ((hg h1).2 hf)
        (ih.2 (e.trans hf))⟩
  | _ => cases hw'

theorem Boolean.bnd?_spec {b : Boolean} {i : String} {f : Arithmetic}
    (h : b.bnd? = some (i, f)) (s : State) :
    b.eval s = decide (s i < f.eval s) := by
  unfold Boolean.bnd? at h
  split at h
  · cases h
    simp only [Boolean.eval, Arithmetic.eval]
    by_cases hc : f.eval s ≤ s i
    · simp [hc]
    · simp [hc]; omega
  · cases h
    rename_i g
    show decide (s i ≤ g.eval s) = decide (s i < g.eval s + 1)
    exact decide_eq_decide.mpr (by omega)
  · simp at h

-- Two bounds: the smaller
-- decides.
theorem Boolean.two_bounds {x b : Boolean} {i : String}
    {f g : Arithmetic} (hx : x.bnd? = some (i, f))
    (hb : b.bnd? = some (i, g)) (s : State) :
    ((Boolean.leq f g).eval s = true → b.eval s = true ∨
        x.eval s = false) ∧
    ((Boolean.leq f g).eval s = false → x.eval s = true ∨
        b.eval s = false) := by
  rw [Boolean.bnd?_spec hx s, Boolean.bnd?_spec hb s]
  simp only [Boolean.eval, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor <;> intro h <;> omega

theorem Boolean.dom_spec {c : Command} {b g b1 b2 : Boolean}
    (h : b.dom c = some (g, b1, b2)) :
    (∀ y ∈ g.vars, c.writes y = false) ∧
    (∀ s, g.eval s = true → b.eval s = b1.eval s) ∧
    (∀ s, g.eval s = false → b.eval s = b2.eval s) := by
  unfold Boolean.dom at h
  dsimp only at h
  split at h
  · rename_i x b
    split at h
    · rename_i j gg hb
      split at h
      · rename_i i f hx
        split at h
        · rename_i hc
          cases h
          obtain ⟨rfl, hok⟩ := hc
          simp only [List.all_eq_true, Bool.not_eq_eq_eq_not,
            Bool.not_true] at hok
          have t2 := Boolean.two_bounds hx hb
          refine ⟨fun y hy => hok y (by simpa [Boolean.vars] using hy),
            ?_, ?_⟩
          · intro s hg
            rcases (t2 s).1 hg with h1 | h1 <;>
              simp [Boolean.eval, h1]
          · intro s hg
            rcases (t2 s).2 hg with h1 | h1 <;>
              simp [Boolean.eval, h1]
        · simp at h
      · split at h
        · rename_i x1 a _
          split at h
          · rename_i i f ha
            split at h
            · rename_i hc
              cases h
              obtain ⟨rfl, hok⟩ := hc
              simp only [List.all_eq_true, Bool.not_eq_eq_eq_not,
                Bool.not_true] at hok
              have t2 := Boolean.two_bounds ha hb
              refine ⟨fun y hy =>
                hok y (by simpa [Boolean.vars] using hy), ?_, ?_⟩
              · intro s hg
                rcases (t2 s).1 hg with h1 | h1 <;>
                  simp [Boolean.eval, h1]
              · intro s hg
                rcases (t2 s).2 hg with h1 | h1 <;>
                  simp [Boolean.eval, h1]
            · simp at h
          · simp at h
        · simp at h
    · simp at h
  · simp at h

-- A loop whose test, while g
-- has the value v (g not
-- written by c), equals b'.
theorem Command.while_guard {b b' g : Boolean} {c : Command} {v : Bool}
    (hw : ∀ y ∈ g.vars, c.writes y = false)
    (he : ∀ s, g.eval s = v → b.eval s = b'.eval s)
    {s s' : State} (h : Exec (.whil b c) s s') (hg : g.eval s = v) :
    Exec (.whil b' c) s s' := by
  generalize hw' : Command.whil b c = w at h
  induction h with
  | whileFalse s _ _ hb =>
    cases hw'
    exact Exec.whileFalse _ _ _ ((he s hg).symm.trans hb)
  | whileTrue s1 s2 s3 _ _ hb h1 _ _ ih2 =>
    cases hw'
    have e : g.eval s2 = g.eval s1 :=
      Boolean.eval_frame g (fun y hy => Command.exec_frame h1 y (hw y hy))
    exact Exec.whileTrue _ _ _ _ _ ((he s1 hg).symm.trans hb) h1
      (ih2 (e.trans hg) rfl)
  | _ => cases hw'

theorem Command.exec_bound (n : Nat) :
    ∀ {b : Boolean} {c : Command} {s s' : State},
      Exec (.whil b c) s s' → Exec (Command.bound n b c) s s' := by
  induction n with
  | zero => intro b c s s' h; exact h
  | succ n ih =>
    intro b c s s' h
    simp only [Command.bound]
    split
    · rename_i g b1 b2 hd
      have d := Boolean.dom_spec hd
      cases hg : g.eval s
      · exact Exec.ifFalse _ _ _ _ _ hg
          (ih (Command.while_guard d.1 d.2.2 h hg))
      · exact Exec.ifTrue _ _ _ _ _ hg
          (ih (Command.while_guard d.1 d.2.1 h hg))
    · exact h

theorem Command.exec_splitLoop (n : Nat) :
    ∀ {b : Boolean} {c : Command} {s s' : State},
      Exec (.whil b c) s s' → Exec (Command.splitLoop n b c) s s' := by
  induction n with
  | zero => intro b c s s' h; exact Command.exec_bound _ h
  | succ n ih =>
    intro b c s s' h
    simp only [Command.splitLoop]
    split
    · rename_i t p q hp
      have hr := Command.pick_good (Command.cuts_good c) hp
      split
      · rename_i hw
        simp only [List.all_eq_true, Bool.not_eq_eq_eq_not,
          Bool.not_true] at hw
        have u := Command.while_unswitch hr.1 hw h
        cases ht : t.eval s
        · exact Exec.ifFalse _ _ _ _ _ ht (ih (u.2 ht))
        · exact Exec.ifTrue _ _ _ _ _ ht (ih (u.1 ht))
      · obtain ⟨m, h1, h2⟩ := Command.while_split hr.1 hr.2
          (q' := q.fx (t.learn false))
          (fun hf hq => Command.exec_fx _ q
            (Boolean.learn_hold t false hf) hq) h
        exact Exec.seq _ _ _ _ _ (ih h1) (ih h2)
    · exact Command.exec_bound _ h

-- Rewriting a loop body.
theorem Command.exec_while_body {b : Boolean} {c c' : Command}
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
-- c.split.
theorem Command.exec_split (c : Command) :
    ∀ {s s' : State}, Exec c s s' → Exec c.split s s' := by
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
    exact Command.exec_splitLoop _ (Command.exec_while_body ih h)
  | skip => intro s s' h; exact h
  | assign => intro s s' h; exact h
