import Imp.Source.Semantics
import Imp.Compiler.Facts
import Imp.Proofs.Simp
import Imp.Proofs.Peel

-- Facts from conditions keep
-- meaning: every run of c is a
-- run of c.facts.

-- Every fact in F holds in s.
def Facts.Hold (F : List Boolean) (s : State) : Prop :=
    ∀ f ∈ F, f.eval s = true

theorem Facts.hold_append {F G : List Boolean} {s : State}
    (hF : Facts.Hold F s) (hG : Facts.Hold G s) :
    Facts.Hold (F ++ G) s := by
  intro f hf
  rcases List.mem_append.mp hf with h | h
  · exact hF f h
  · exact hG f h

-- What b teaches, when it has
-- the value v, holds.
theorem Boolean.learn_hold (b : Boolean) :
    ∀ (v : Bool) {s : State}, b.eval s = v →
      Facts.Hold (b.learn v) s := by
  induction b with
  | tru => intro v s _ f hf; cases v <;> simp [Boolean.learn] at hf
  | fal => intro v s _ f hf; cases v <;> simp [Boolean.learn] at hf
  | eq a b =>
    intro v s h f hf
    cases v <;> simp [Boolean.learn] at hf <;> subst hf <;>
      simp_all [Boolean.eval]
  | leq a b =>
    intro v s h f hf
    cases v <;> simp [Boolean.learn] at hf <;> subst hf <;>
      simp_all [Boolean.eval]
  | not b ih =>
    intro v s h
    simp only [Boolean.learn]
    apply ih
    cases hb : b.eval s <;> simp_all [Boolean.eval]
  | and a b iha ihb =>
    intro v s h
    cases v
    · intro f hf; simp [Boolean.learn] at hf
    · simp only [Boolean.learn]
      simp only [Boolean.eval, Bool.and_eq_true] at h
      exact Facts.hold_append (iha true h.1) (ihb true h.2)

theorem Boolean.eval_eq_true {a b : Arithmetic} {s : State} :
    (Boolean.eq a b).eval s = true ↔ a.eval s = b.eval s := by
  simp [Boolean.eval]

theorem Boolean.eval_leq_true {a b : Arithmetic} {s : State} :
    (Boolean.leq a b).eval s = true ↔ a.eval s ≤ b.eval s := by
  simp [Boolean.eval]

theorem Boolean.eval_not_true {b : Boolean} {s : State} :
    (Boolean.not b).eval s = true ↔ ¬ b.eval s = true := by
  cases h : b.eval s <;> simp [Boolean.eval, h]

theorem Arithmetic.eval_num {n : Nat} {s : State} :
    (Arithmetic.num n).eval s = n := rfl

-- A range test means what it
-- says.
theorem Boolean.range?_spec {b : Boolean} {x : Arithmetic} {l : Nat}
    {h : Option Nat} (s : State)
    (hr : b.range? = some (x, l, h)) :
    b.eval s = true ↔
      (l ≤ x.eval s ∧ ∀ m, h = some m → x.eval s ≤ m) := by
  unfold Boolean.range? at hr
  split at hr
  all_goals first
    | (simp at hr; done)
    | skip
  all_goals (try split at hr)
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    simp only [Boolean.eval_eq_true, Boolean.eval_leq_true,
      Boolean.eval_not_true, Arithmetic.eval_num,
      Option.some.injEq, forall_eq', reduceCtorEq,
      false_implies, implies_true, and_true]
    all_goals omega

theorem Range.sub_spec {l1 l2 v : Nat} {h1 h2 : Option Nat}
    (hs : Range.sub l1 h1 l2 h2 = true)
    (h : l1 ≤ v ∧ ∀ m, h1 = some m → v ≤ m) :
    l2 ≤ v ∧ ∀ m, h2 = some m → v ≤ m := by
  unfold Range.sub at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  refine ⟨by omega, ?_⟩
  intro m hm
  subst hm
  cases h1 with
  | none => simp at hs
  | some a =>
    simp at hs
    have := h.2 a rfl
    omega

theorem Range.apart_spec {l1 l2 v : Nat} {h1 h2 : Option Nat}
    (hs : Range.apart l1 h1 l2 h2 = true)
    (h : l1 ≤ v ∧ ∀ m, h1 = some m → v ≤ m) :
    ¬ (l2 ≤ v ∧ ∀ m, h2 = some m → v ≤ m) := by
  intro h'
  unfold Range.apart at hs
  simp only [Bool.or_eq_true] at hs
  rcases hs with hs | hs
  · cases h1 with
    | none => simp at hs
    | some a =>
      simp at hs
      have := h.2 a rfl
      omega
  · cases h2 with
    | none => simp at hs
    | some b =>
      simp at hs
      have := h'.2 b rfl
      omega

theorem Boolean.inRange_spec {f q : Boolean} {v : Bool}
    {s : State} (hf : f.eval s = true)
    (h : f.inRange q = some v) : q.eval s = v := by
  unfold Boolean.inRange at h
  split at h
  · rename_i x l1 h1 y l2 h2 hfr hqr
    split at h
    · rename_i hxy
      subst hxy
      have e1 := (Boolean.range?_spec s hfr).mp hf
      have e2 := Boolean.range?_spec (s := s) hqr
      split at h
      · rename_i hs
        cases h
        exact e2.mpr (Range.sub_spec hs e1)
      · split at h
        · rename_i hs
          cases h
          cases hq : q.eval s
          · rfl
          · exact absurd (e2.mp hq) (Range.apart_spec hs e1)
        · simp at h
    · simp at h
  · simp at h

theorem Boolean.rel_spec {f q : Boolean} {v : Bool}
    {s : State} (hf : f.eval s = true)
    (h : f.rel q = some v) : q.eval s = v := by
  unfold Boolean.rel at h
  split at h
  all_goals (try simp at h; done)
  all_goals
    split at h
    · rename_i hc
      cases h
      first
        | (rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [Boolean.eval] at hf ⊢ <;> omega)
        | (obtain ⟨rfl, rfl⟩ := hc
           simp [Boolean.eval] at hf ⊢ <;> omega)
    · simp at h

theorem Boolean.implies_spec {f q : Boolean} {v : Bool}
    {s : State} (hf : f.eval s = true)
    (h : f.implies q = some v) : q.eval s = v := by
  unfold Boolean.implies at h
  split at h
  · rename_i he
    subst he
    cases h
    exact hf
  · split at h
    · rename_i he
      subst he
      cases h
      cases hq : q.eval s
      · rfl
      · simp [Boolean.eval, hq] at hf
    · split at h
      · rename_i w hw
        cases h
        exact Boolean.rel_spec hf hw
      · exact Boolean.inRange_spec hf h

theorem Boolean.known_spec {F : List Boolean} {q : Boolean}
    {v : Bool} {s : State} (hF : Facts.Hold F s)
    (h : Boolean.known F q = some v) : q.eval s = v := by
  induction F with
  | nil => simp [Boolean.known] at h
  | cons f F ih =>
    unfold Boolean.known at h
    split at h
    · rename_i w hw
      cases h
      exact Boolean.implies_spec
        (hF f List.mem_cons_self) hw
    · exact ih (fun g hg => hF g (List.mem_cons_of_mem _ hg)) h

-- Bounds through one step hold.
theorem Facts.ups_hold {a : Arithmetic} {y : String}
    {s : State} (ha : a.eval s ≤ s y) :
    ∀ {G : List Boolean}, Facts.Hold G s →
      Facts.Hold (Facts.ups a y G) s := by
  intro G
  induction G with
  | nil => intro _ f hf; simp [Facts.ups] at hf
  | cons g G ih =>
    intro hG
    have hG' : Facts.Hold G s :=
      fun f hf => hG f (List.mem_cons_of_mem _ hf)
    unfold Facts.ups
    split
    · rename_i z l h hr
      split
      · rename_i hz
        subst hz
        intro f hf
        rcases List.mem_cons.mp hf with hf | hf
        · subst hf
          have e := (Boolean.range?_spec s hr).mp
            (hG g List.mem_cons_self)
          have e2 := e.2 h rfl
          refine Boolean.eval_leq_true.mpr ?_
          simp only [Arithmetic.eval] at e2 ⊢
          omega
        · exact ih hG' f hf
      · exact ih hG'
    · exact ih hG'

theorem Facts.chain_hold {G : List Boolean} {s : State}
    (hG : Facts.Hold G s) :
    ∀ {F : List Boolean}, Facts.Hold F s →
      Facts.Hold (Facts.chain G F) s := by
  intro F
  induction F with
  | nil => intro _ f hf; simp [Facts.chain] at hf
  | cons g F ih =>
    intro hF
    have hF' : Facts.Hold F s :=
      fun f hf => hF f (List.mem_cons_of_mem _ hf)
    cases g with
    | leq a b =>
      cases b with
      | var y =>
        simp only [Facts.chain]
        have e := Boolean.eval_leq_true.mp (hF _ List.mem_cons_self)
        exact Facts.hold_append (Facts.ups_hold e hG) (ih hF')
      | _ => simp only [Facts.chain]; exact ih hF'
    | _ => simp only [Facts.chain]; exact ih hF'

-- Deciding with facts keeps
-- the value.
theorem Boolean.eval_dec {F : List Boolean} {s : State}
    (hF : Facts.Hold F s) (b : Boolean) :
    (b.dec F).eval s = b.eval s := by
  induction b generalizing F with
  | tru => rfl
  | fal => rfl
  | not b ih =>
    simp only [Boolean.dec, Boolean.eval_mkNot, ih hF]
    simp [Boolean.eval]
  | and a b iha ihb =>
    simp only [Boolean.dec, Boolean.eval_mkAnd, iha hF]
    cases ha : a.eval s
    · simp [Boolean.eval, ha]
    · rw [ihb (Facts.hold_append hF
        (Boolean.learn_hold a true ha))]
      simp [Boolean.eval, ha]
  | eq a b =>
    simp only [Boolean.dec]
    split
    · rename_i h
      rw [Boolean.known_spec (Facts.hold_append hF
        (Facts.chain_hold hF hF)) h]; rfl
    · rename_i h
      rw [Boolean.known_spec (Facts.hold_append hF
        (Facts.chain_hold hF hF)) h]; rfl
    · rfl
  | leq a b =>
    simp only [Boolean.dec]
    split
    · rename_i h
      rw [Boolean.known_spec (Facts.hold_append hF
        (Facts.chain_hold hF hF)) h]; rfl
    · rename_i h
      rw [Boolean.known_spec (Facts.hold_append hF
        (Facts.chain_hold hF hF)) h]; rfl
    · rfl

-- Values of unread variables
-- don't matter.
theorem Arithmetic.eval_frame (a : Arithmetic) {s s' : State}
    (h : ∀ y ∈ a.vars, s' y = s y) : a.eval s' = a.eval s := by
  induction a with
  | num n => rfl
  | var x => exact h x (by simp [Arithmetic.vars])
  | add a b iha ihb =>
    simp only [Arithmetic.eval]
    rw [iha (fun y hy => h y (by simp [Arithmetic.vars, hy])),
      ihb (fun y hy => h y (by simp [Arithmetic.vars, hy]))]
  | sub a b iha ihb =>
    simp only [Arithmetic.eval]
    rw [iha (fun y hy => h y (by simp [Arithmetic.vars, hy])),
      ihb (fun y hy => h y (by simp [Arithmetic.vars, hy]))]
  | mul a b iha ihb =>
    simp only [Arithmetic.eval]
    rw [iha (fun y hy => h y (by simp [Arithmetic.vars, hy])),
      ihb (fun y hy => h y (by simp [Arithmetic.vars, hy]))]

theorem Boolean.eval_frame (b : Boolean) {s s' : State}
    (h : ∀ y ∈ b.vars, s' y = s y) : b.eval s' = b.eval s := by
  induction b with
  | tru => rfl
  | fal => rfl
  | eq a b =>
    simp only [Boolean.eval]
    rw [Arithmetic.eval_frame a
        (fun y hy => h y (by simp [Boolean.vars, hy])),
      Arithmetic.eval_frame b
        (fun y hy => h y (by simp [Boolean.vars, hy]))]
  | leq a b =>
    simp only [Boolean.eval]
    rw [Arithmetic.eval_frame a
        (fun y hy => h y (by simp [Boolean.vars, hy])),
      Arithmetic.eval_frame b
        (fun y hy => h y (by simp [Boolean.vars, hy]))]
  | not b ih =>
    simp only [Boolean.eval]
    rw [ih (fun y hy => h y (by simp [Boolean.vars, hy]))]
  | and a b iha ihb =>
    simp only [Boolean.eval]
    rw [iha (fun y hy => h y (by simp [Boolean.vars, hy])),
      ihb (fun y hy => h y (by simp [Boolean.vars, hy]))]

theorem Facts.hold_kill {F : List Boolean} {s : State}
    (c : Command) (h : Facts.Hold F s) :
    Facts.Hold (Facts.kill F c) s := by
  intro f hf
  simp only [Facts.kill, List.mem_filter] at hf
  exact h f hf.1

theorem Command.ups_assign {x : String} {a : Arithmetic}
    (h : (Command.assign x a).ups x = true) :
    ∃ b, a = .add (.var x) b := by
  cases a with
  | add a1 a2 =>
    cases a1 <;> simp_all [Command.ups]
  | _ => simp [Command.ups] at h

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

-- A run of c only raises x,
-- when c only raises x.
theorem Command.ups_le {c : Command} {s s' : State}
    (h : Exec c s s') (x : String) (hx : c.ups x = true) :
    s x ≤ s' x := by
  induction h with
  | skip => exact Nat.le_refl _
  | assign s y a =>
    by_cases hy : x = y
    · subst hy
      obtain ⟨b, rfl⟩ := Command.ups_assign hx
      simp [State.set, Arithmetic.eval]
    · simp [State.set, hy]
  | seq _ _ _ _ _ _ _ ih1 ih2 =>
    simp only [Command.ups, Bool.and_eq_true] at hx
    exact Nat.le_trans (ih1 hx.1) (ih2 hx.2)
  | ifTrue _ _ _ _ _ _ _ ih =>
    simp only [Command.ups, Bool.and_eq_true] at hx
    exact ih hx.1
  | ifFalse _ _ _ _ _ _ _ ih =>
    simp only [Command.ups, Bool.and_eq_true] at hx
    exact ih hx.2
  | whileFalse => exact Nat.le_refl _
  | whileTrue _ _ _ _ _ _ _ _ ih1 ih2 =>
    exact Nat.le_trans (ih1 (by simpa [Command.ups] using hx))
      (ih2 hx)

-- A fact c keeps survives a
-- run of c.
theorem Facts.keeps_exec {c : Command} {f : Boolean}
    {s s' : State} (hk : Facts.keeps c f = true)
    (hf : f.eval s = true) (h : Exec c s s') :
    f.eval s' = true := by
  revert hk
  unfold Facts.keeps
  split
  · rename_i n x
    intro hk
    have := Command.ups_le h x hk
    have e1 := Boolean.eval_leq_true.mp hf
    refine Boolean.eval_leq_true.mpr ?_
    simp only [Arithmetic.eval] at e1 ⊢
    omega
  · rename_i x n
    intro hk
    have := Command.ups_le h x hk
    have e1 := Boolean.eval_not_true.mp hf
    refine Boolean.eval_not_true.mpr ?_
    rw [Boolean.eval_leq_true] at e1 ⊢
    simp only [Arithmetic.eval] at e1 ⊢
    omega
  · intro hk
    simp only [List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hk
    rw [Boolean.eval_frame f
      (fun y hy => Command.exec_frame h y (hk y hy))]
    exact hf

-- What kill F c keeps survives
-- a run of c.
theorem Facts.hold_kill_exec {F : List Boolean} {c : Command}
    {s s' : State} (hs : Facts.Hold (Facts.kill F c) s)
    (h : Exec c s s') : Facts.Hold (Facts.kill F c) s' := by
  intro f hf
  have hf' := hf
  simp only [Facts.kill, List.mem_filter] at hf'
  exact Facts.keeps_exec hf'.2 (hs f hf) h

-- A loop keeps what its body
-- keeps.
theorem Facts.keeps_whil {b : Boolean} {c : Command}
    (f : Boolean) :
    Facts.keeps (.whil b c) f = Facts.keeps c f := by
  unfold Facts.keeps
  split <;> simp [Command.ups, Command.writes]

-- A loop ends with its
-- condition false.
theorem Command.exec_while_false {b : Boolean} {c : Command}
    {s s' : State} (h : Exec (.whil b c) s s') :
    b.eval s' = false := by
  generalize hw : Command.whil b c = w at h
  induction h with
  | whileFalse _ _ _ hf => cases hw; exact hf
  | whileTrue _ _ _ _ _ _ _ _ _ ih2 => exact ih2 hw
  | _ => cases hw

-- post F c holds after c.
theorem Command.hold_post (c : Command) :
    ∀ (F : List Boolean) {s s' : State}, Facts.Hold F s →
      Exec c s s' → Facts.Hold (c.post F) s' := by
  induction c with
  | seq c1 c2 ih1 ih2 =>
    intro F s s' hF h
    cases h with
    | seq _ s1 _ _ _ h1 h2 =>
      exact ih2 _ (ih1 F hF h1) h2
  | whil b c _ =>
    intro F s s' hF h
    simp only [Command.post]
    refine Facts.hold_append ?_
      (Boolean.learn_hold b false (Command.exec_while_false h))
    intro f hf
    have hf' := hf
    simp only [Facts.kill, List.mem_filter] at hf'
    exact Facts.keeps_exec
      ((Facts.keeps_whil f).trans hf'.2) (hF f hf'.1) h
  | skip =>
    intro F s s' hF h
    exact Facts.hold_kill_exec (Facts.hold_kill _ hF) h
  | assign x a =>
    intro F s s' hF h
    simp only [Command.post]
    refine Facts.hold_append
      (Facts.hold_kill_exec (Facts.hold_kill _ hF) h) ?_
    cases h
    split
    · intro f hf; simp at hf
    · rename_i hr
      intro f hf
      simp only [List.mem_singleton] at hf
      subst hf
      simp [Boolean.eval, Arithmetic.eval, State.set,
        Arithmetic.eval_set_of_reads a x _ s (by simpa using hr)]
  | ifte =>
    intro F s s' hF h
    exact Facts.hold_kill_exec (Facts.hold_kill _ hF) h

-- The pass keeps every run.
theorem Command.exec_fx (F : List Boolean) (c : Command) :
    ∀ {s s' : State}, Facts.Hold F s → Exec c s s' →
      Exec (c.fx F) s s' := by
  fun_induction Command.fx F c with
  | case1 F b x y r hd ih =>
    intro s s' hF h
    have hb := Boolean.eval_dec hF b
    rw [hd] at hb
    cases h with
    | seq _ s1 _ _ _ h1 h2 =>
      cases h1 with
      | ifTrue _ _ _ _ _ _ hx => exact ih hF (Exec.seq _ _ _ _ _ hx h2)
      | ifFalse _ _ _ _ _ hf _ =>
        simp [Boolean.eval] at hb; simp_all
  | case2 F b x y r hd ih =>
    intro s s' hF h
    have hb := Boolean.eval_dec hF b
    rw [hd] at hb
    cases h with
    | seq _ s1 _ _ _ h1 h2 =>
      cases h1 with
      | ifTrue _ _ _ _ _ ht _ =>
        simp [Boolean.eval] at hb; simp_all
      | ifFalse _ _ _ _ _ _ hy => exact ih hF (Exec.seq _ _ _ _ _ hy h2)
  | case3 F b x y r F1 F2 x1 y1 r0 p1 p2 _ _ _ _ _ _ ih2 ih1 =>
    intro s s' hF h
    have hb := Boolean.eval_dec hF b
    cases h with
    | seq _ s1 _ _ _ h1 h2 =>
      cases h1 with
      | ifTrue _ _ _ _ _ ht hx =>
        exact Exec.ifTrue _ _ _ _ _ (hb.trans ht)
          (ih2 (Facts.hold_append hF (Boolean.learn_hold b true ht))
            (Exec.seq _ _ _ _ _ hx h2))
      | ifFalse _ _ _ _ _ hf hy =>
        exact Exec.ifFalse _ _ _ _ _ (hb.trans hf)
          (ih1 (Facts.hold_append hF (Boolean.learn_hold b false hf))
            (Exec.seq _ _ _ _ _ hy h2))
  | case4 F b x y r F1 F2 x1 y1 r0 p1 p2 _ _ _ ih5 ih4 ih3 _ _ =>
    intro s s' hF h
    have hb := Boolean.eval_dec hF b
    cases h with
    | seq _ s1 _ _ _ h1 h2 =>
      have hK := Facts.hold_kill_exec (Facts.hold_kill _ hF) h1
      refine Exec.seq _ _ _ _ _ ?_ (ih3 hK h2)
      cases h1 with
      | ifTrue _ _ _ _ _ ht hx =>
        exact Exec.ifTrue _ _ _ _ _ (hb.trans ht)
          (ih5 (Facts.hold_append hF (Boolean.learn_hold b true ht)) hx)
      | ifFalse _ _ _ _ _ hf hy =>
        exact Exec.ifFalse _ _ _ _ _ (hb.trans hf)
          (ih4 (Facts.hold_append hF (Boolean.learn_hold b false hf)) hy)
  | case5 F c1 c2 _ ih2 ih1 =>
    intro s s' hF h
    cases h with
    | seq _ s1 _ _ _ h1 h2 =>
      exact Exec.seq _ _ _ _ _ (ih2 hF h1)
        (ih1 (Command.hold_post c1 F hF h1) h2)
  | case6 F b x y hd ih =>
    intro s s' hF h
    have hb := Boolean.eval_dec hF b
    rw [hd] at hb
    cases h with
    | ifTrue _ _ _ _ _ _ hx => exact ih hF hx
    | ifFalse _ _ _ _ _ hf _ =>
      simp [Boolean.eval] at hb; simp_all
  | case7 F b x y hd ih =>
    intro s s' hF h
    have hb := Boolean.eval_dec hF b
    rw [hd] at hb
    cases h with
    | ifTrue _ _ _ _ _ ht _ =>
      simp [Boolean.eval] at hb; simp_all
    | ifFalse _ _ _ _ _ _ hy => exact ih hF hy
  | case8 F b x y _ _ ih2 ih1 =>
    intro s s' hF h
    have hb := Boolean.eval_dec hF b
    cases h with
    | ifTrue _ _ _ _ _ ht hx =>
      exact Exec.ifTrue _ _ _ _ _ (hb.trans ht)
        (ih2 (Facts.hold_append hF (Boolean.learn_hold b true ht)) hx)
    | ifFalse _ _ _ _ _ hf hy =>
      exact Exec.ifFalse _ _ _ _ _ (hb.trans hf)
        (ih1 (Facts.hold_append hF (Boolean.learn_hold b false hf)) hy)
  | case9 F b c hd =>
    intro s s' hF h
    have hb := Boolean.eval_dec hF b
    rw [hd] at hb
    cases h with
    | whileFalse => exact Exec.skip _
    | whileTrue _ _ _ _ _ ht _ _ =>
      simp [Boolean.eval] at hb; simp_all
  | case10 F b c _ K ih =>
    intro s s' hF h
    have hK := Facts.hold_kill c hF
    clear hF
    generalize hw : Command.whil b c = w at h
    induction h with
    | whileFalse s _ _ hf =>
      cases hw
      exact Exec.whileFalse _ _ _
        ((Boolean.eval_dec hK b).trans hf)
    | whileTrue s s1 s2 _ _ ht h1 _ _ ih' =>
      cases hw
      exact Exec.whileTrue _ _ _ _ _
        ((Boolean.eval_dec hK b).trans ht)
        (ih (Facts.hold_append hK (Boolean.learn_hold b true ht)) h1)
        (ih' (Facts.hold_kill_exec hK h1) rfl)
    | _ => cases hw
  | case11 F c =>
    intro s s' _ h
    exact h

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

-- Moving seqs right keeps runs.
theorem Command.exec_app (a : Command) :
    ∀ (r : Command) {s s' : State},
      Exec (.seq a r) s s' → Exec (a.app r) s s' := by
  induction a with
  | seq a b _ ihb =>
    intro r s s' h
    cases h with
    | seq _ s1 _ _ _ h1 h2 =>
      cases h1 with
      | seq _ s2 _ _ _ ha hb =>
        exact Exec.seq _ _ _ _ _ ha (ihb r (Exec.seq _ _ _ _ _ hb h2))
  | skip => intro r s s' h; exact h
  | assign => intro r s s' h; exact h
  | ifte => intro r s s' h; exact h
  | whil => intro r s s' h; exact h

theorem Command.exec_ra (c : Command) :
    ∀ {s s' : State}, Exec c s s' → Exec c.ra s s' := by
  induction c with
  | seq c1 c2 ih1 ih2 =>
    intro s s' h
    cases h with
    | seq _ s1 _ _ _ h1 h2 =>
      exact Command.exec_app _ _
        (Exec.seq _ _ _ _ _ (ih1 h1) (ih2 h2))
  | ifte b c1 c2 ih1 ih2 =>
    intro s s' h
    cases h with
    | ifTrue _ _ _ _ _ ht hx => exact Exec.ifTrue _ _ _ _ _ ht (ih1 hx)
    | ifFalse _ _ _ _ _ hf hy => exact Exec.ifFalse _ _ _ _ _ hf (ih2 hy)
  | whil b c ih =>
    intro s s' h
    exact Command.exec_while_body ih h
  | skip => intro s s' h; exact h
  | assign => intro s s' h; exact h

-- Every run of c is a run of
-- c.facts.
theorem Command.exec_facts {c : Command} {s s' : State}
    (h : Exec c s s') : Exec c.facts s s' :=
  Command.exec_fx [] c.ra (by intro f hf; simp at hf)
    (Command.exec_ra c h)
