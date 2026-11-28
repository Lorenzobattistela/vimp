import Imp.Source.Semantics
import Imp.Compiler.Tif
import Imp.Proofs.Facts
import Imp.Proofs.Sink

-- Threading ifs keeps meaning:
-- every run of c is a run of
-- c.tifs.

open Arithmetic Boolean Command

-- A run of c splits at its
-- first command.
theorem Tif.exec_hd_tl {c : Command} {s s' : State}
    (h : Exec c s s') :
    ∃ s1, Exec (Tif.hd c) s s1 ∧ Exec (Tif.tl c) s1 s' := by
  cases c with
  | seq a r =>
    cases h with
    | seq _ s1 _ _ _ h1 h2 => exact ⟨s1, h1, h2⟩
  | skip => exact ⟨s', h, Exec.skip _⟩
  | assign => exact ⟨s', h, Exec.skip _⟩
  | ifte => exact ⟨s', h, Exec.skip _⟩
  | whil => exact ⟨s', h, Exec.skip _⟩

-- Each x = e found holds.
theorem Tif.eqs_hold {G : List Boolean} {s : State}
    (hG : Facts.Hold G s) :
    ∀ p ∈ Tif.eqs G, s p.1 = p.2.eval s := by
  induction G with
  | nil => intro p hp; simp [Tif.eqs] at hp
  | cons f G ih =>
    have hG' : Facts.Hold G s :=
      fun g hg => hG g (List.mem_cons_of_mem _ hg)
    intro p hp
    cases f with
    | eq a e =>
      cases a with
      | var x =>
        simp only [Tif.eqs, List.mem_cons] at hp
        rcases hp with hp | hp
        · subst hp
          have := hG _ List.mem_cons_self
          simp only [Boolean.eval, Arithmetic.eval] at this
          exact of_decide_eq_true this
        · exact ih hG' p hp
      | _ => exact ih hG' p (by simpa [Tif.eqs] using hp)
    | _ => exact ih hG' p (by simpa [Tif.eqs] using hp)

theorem Tif.eval_trys {G : List Boolean} {s : State}
    (hG : Facts.Hold G s) (q : Boolean) :
    ∀ (L : List (String × Arithmetic)),
      (∀ p ∈ L, s p.1 = p.2.eval s) →
      (Tif.trys G q L).eval s = q.eval s := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons p L ih =>
    intro hL
    obtain ⟨x, e⟩ := p
    have hx : s x = e.eval s := hL _ List.mem_cons_self
    have hq : (((q.sbs (Sink.sub x e)).simp).dec G).eval s
        = q.eval s := by
      rw [Boolean.eval_dec hG, Sink.eval_b, ← hx, State.set_self]
    simp only [Tif.trys]
    split
    · rename_i h; rw [h] at hq; exact hq
    · rename_i h; rw [h] at hq; exact hq
    · exact ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))

-- Deciding keeps the value.
theorem Tif.eval_dec {G : List Boolean} {s : State}
    (hG : Facts.Hold G s) (q : Boolean) :
    (Tif.dec G q).eval s = q.eval s := by
  have hq := Boolean.eval_dec hG q
  simp only [Tif.dec]
  split
  · rename_i h; rw [h] at hq; exact hq
  · rename_i h; rw [h] at hq; exact hq
  · rw [Tif.eval_trys hG _ _ (Tif.eqs_hold hG), hq]

-- Picking a branch the facts
-- decide keeps the run.
theorem Tif.exec_pick {G : List Boolean} {c : Command} {s s' : State}
    (hG : Facts.Hold G s) (h : Exec c s s') :
    Exec (Tif.pick G c) s s' := by
  cases c with
  | ifte g X Y =>
    have hg := Tif.eval_dec hG g
    simp only [Tif.pick]
    split
    · rename_i hd
      rw [hd] at hg
      split
      · cases h with
        | ifTrue _ _ _ _ _ _ hx => exact hx
        | ifFalse _ _ _ _ _ hf _ =>
          simp [Boolean.eval] at hg; simp_all
      · exact h
    · rename_i hd
      rw [hd] at hg
      split
      · cases h with
        | ifTrue _ _ _ _ _ ht _ =>
          simp [Boolean.eval] at hg; simp_all
        | ifFalse _ _ _ _ _ _ hy => exact hy
      · exact h
    · exact h
  | whil g X =>
    have hg := Tif.eval_dec hG g
    simp only [Tif.pick]
    split
    · rename_i hd
      rw [hd] at hg
      cases h with
      | whileFalse => exact Exec.skip _
      | whileTrue _ _ _ _ _ ht _ _ =>
        simp [Boolean.eval] at hg; simp_all
    · exact h
  | assign z e =>
    simp only [Tif.pick]
    split
    · rename_i he
      cases h
      have := Arithmetic.fold_eval s (e.subst (Facts.val G))
      rw [he, Arithmetic.eval_subst (Facts.val_agree hG)] at this
      rw [← this]
      simp only [Arithmetic.eval]
      rw [State.set_self]
      exact Exec.skip _
    · exact h
  | _ => simpa [Tif.pick] using h

-- The pass keeps every run.
theorem Command.exec_tif (F : List Boolean) (c : Command) :
    ∀ {s s' : State}, Facts.Hold F s → Exec c s s' →
      Exec (c.tif F) s s' := by
  fun_induction Command.tif F c with
  | case1 F t b x y _ _ _ _ _ _ ih2 ih1 =>
    intro s s' hF h
    cases h with
    | seq _ s1 _ _ _ h1 h2 =>
      exact Exec.seq _ _ _ _ _ (ih2 hF h1)
        (ih1 (Command.hold_post _ F hF h1) h2)
  | case2 F t b x y F1 F2 hh h1 h2 _ ih3 ih2 ih1 =>
    intro s s' hF h
    have hb := Tif.eval_dec hF b
    cases h with
    | seq _ s1 _ _ _ e1 e2 =>
      obtain ⟨s2, eh, et⟩ := Tif.exec_hd_tl e2
      have hP := Command.hold_post _ _
        (Command.hold_post _ F hF e1) eh
      refine Exec.seq _ _ _ _ _ ?_ (ih1 hP et)
      cases e1 with
      | ifTrue _ _ _ _ _ ht hx =>
        have hF1 : Facts.Hold F1 s :=
          Facts.hold_append hF (Boolean.learn_hold b true ht)
        exact Exec.ifTrue _ _ _ _ _ (hb.trans ht)
          (ih3 hF1 (Command.exec_app _ _ (Exec.seq _ _ _ _ _ hx
            (Tif.exec_pick (Command.hold_post x F1 hF1 hx) eh))))
      | ifFalse _ _ _ _ _ hf hy =>
        have hF2 : Facts.Hold F2 s :=
          Facts.hold_append hF (Boolean.learn_hold b false hf)
        exact Exec.ifFalse _ _ _ _ _ (hb.trans hf)
          (ih2 hF2 (Command.exec_app _ _ (Exec.seq _ _ _ _ _ hy
            (Tif.exec_pick (Command.hold_post y F2 hF2 hy) eh))))
  | case3 F t b c _ _ _ _ ih2 ih1 =>
    intro s s' hF h
    cases h with
    | seq _ s1 _ _ _ h1 h2 =>
      exact Exec.seq _ _ _ _ _ (ih2 hF h1)
        (ih1 (Command.hold_post _ F hF h1) h2)
  | case4 F t b c G hh h0 _ F1 F3 ih5 ih4 ih3 ih2 ih1 =>
    intro s s' hF h
    have hb := Tif.eval_dec hF b
    cases h with
    | seq _ s1 _ _ _ e1 e2 =>
      obtain ⟨s2, eh, et⟩ := Tif.exec_hd_tl e2
      have hP := Command.hold_post _ _
        (Command.hold_post _ F hF e1) eh
      refine Exec.seq _ _ _ _ _ ?_ (ih1 hP et)
      cases e1 with
      | whileTrue _ s3 _ _ _ ht hc hw =>
        have hF1 : Facts.Hold F1 s :=
          Facts.hold_append hF (Boolean.learn_hold b true ht)
        have hc' := Command.hold_post c F1 hF1 hc
        exact Exec.ifTrue _ _ _ _ _ (hb.trans ht)
          (Exec.seq _ _ _ _ _ (ih5 hF1 hc)
            (Exec.seq _ _ _ _ _ (ih4 hc' hw)
              (ih3 (Command.hold_post _ _ hc' hw) eh)))
      | whileFalse _ _ _ hf =>
        have hG : Facts.Hold G s :=
          Facts.hold_append hF (Boolean.learn_hold b false hf)
        exact Exec.ifFalse _ _ _ _ _ (hb.trans hf)
          (ih2 hG (Tif.exec_pick hG eh))
  | case5 F t c _ _ ih2 ih1 =>
    intro s s' hF h
    cases h with
    | seq _ s1 _ _ _ h1 h2 =>
      exact Exec.seq _ _ _ _ _ (ih2 hF h1)
        (ih1 (Command.hold_post c F hF h1) h2)
  | case6 F b x y hd ih =>
    intro s s' hF h
    have hb := Tif.eval_dec hF b
    rw [hd] at hb
    cases h with
    | ifTrue _ _ _ _ _ _ hx => exact ih hF hx
    | ifFalse _ _ _ _ _ hf _ =>
      simp [Boolean.eval] at hb; simp_all
  | case7 F b x y hd ih =>
    intro s s' hF h
    have hb := Tif.eval_dec hF b
    rw [hd] at hb
    cases h with
    | ifTrue _ _ _ _ _ ht _ =>
      simp [Boolean.eval] at hb; simp_all
    | ifFalse _ _ _ _ _ _ hy => exact ih hF hy
  | case8 F b x y _ _ ih2 ih1 =>
    intro s s' hF h
    have hb := Tif.eval_dec hF b
    cases h with
    | ifTrue _ _ _ _ _ ht hx =>
      exact Exec.ifTrue _ _ _ _ _ (hb.trans ht)
        (ih2 (Facts.hold_append hF (Boolean.learn_hold b true ht)) hx)
    | ifFalse _ _ _ _ _ hf hy =>
      exact Exec.ifFalse _ _ _ _ _ (hb.trans hf)
        (ih1 (Facts.hold_append hF (Boolean.learn_hold b false hf)) hy)
  | case9 F b c hd =>
    intro s s' hF h
    have hb := Tif.eval_dec hF b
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
        ((Tif.eval_dec hK b).trans hf)
    | whileTrue s s1 s2 _ _ ht h1 _ _ ih' =>
      cases hw
      exact Exec.whileTrue _ _ _ _ _
        ((Tif.eval_dec hK b).trans ht)
        (ih (Facts.hold_append hK (Boolean.learn_hold b true ht)) h1)
        (ih' (Facts.hold_kill_exec hK h1) rfl)
    | _ => cases hw
  | case11 F c =>
    intro s s' _ h
    exact h

-- Every run of c is a run of
-- c.tifs.
theorem Command.exec_tifs {c : Command} {s s' : State}
    (h : Exec c s s') : Exec c.tifs s s' :=
  Command.exec_tif [] c.ra (by intro f hf; simp at hf)
    (Command.exec_ra c h)
