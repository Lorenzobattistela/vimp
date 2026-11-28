import Imp.Source.Semantics
import Imp.Compiler.Close
import Imp.Proofs.Facts

-- Closed forms keep meaning:
-- every run of c is a run of
-- c.close.

open Arithmetic Boolean Command

-- Running a list in order.
def Asgs.run (s : State) : Asgs → State
    | [] => s
    | (x, a) :: L => Asgs.run (State.set s x (a.eval s)) L

-- All values read from s, set
-- on top of B.
def Asgs.par (s B : State) : Asgs → State
    | [] => B
    | (x, a) :: L => State.set (Asgs.par s B L) x (a.eval s)

theorem Asgs.run_append (L1 L2 : Asgs) (s : State) :
    Asgs.run s (L1 ++ L2) = Asgs.run (Asgs.run s L1) L2 := by
  induction L1 generalizing s with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨x, a⟩ := p
    simp only [List.cons_append, Asgs.run]
    exact ih _

theorem Asgs.par_append (L1 L2 : Asgs) (s B : State) :
    Asgs.par s B (L1 ++ L2) = Asgs.par s (Asgs.par s B L2) L1 := by
  induction L1 with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨x, a⟩ := p
    simp only [List.cons_append, Asgs.par, ih]

-- Writes to different
-- variables commute.
theorem State.set_comm (S : State) {x z : String} (v w : Nat)
    (h : x ≠ z) :
    State.set (State.set S x v) z w
      = State.set (State.set S z w) x v := by
  funext y
  simp only [State.set]
  by_cases hz : y = z
  · subst hz; simp [Ne.symm h]
  · simp [hz]

theorem Asgs.par_set (s B : State) {x : String} (v : Nat) :
    ∀ L : Asgs, x ∉ L.map Prod.fst →
      Asgs.par s (State.set B x v) L
        = State.set (Asgs.par s B L) x v
  | [], _ => rfl
  | (z, b) :: L, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [Asgs.par]
    rw [Asgs.par_set s B v L h.2, State.set_comm _ _ _ h.1]

theorem Asgs.par_out (s B : State) {y : String} :
    ∀ L : Asgs, y ∉ L.map Prod.fst →
      Asgs.par s B L y = B y
  | [], _ => rfl
  | (z, b) :: L, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [Asgs.par, State.set, h.1, ite_false]
    exact Asgs.par_out s B L h.2

theorem Asgs.ok_iff {x : String} {a : Arithmetic} {L : Asgs}
    {W : List String} :
    Asgs.ok ((x, a) :: L) W = true ↔
      ((∀ y ∈ a.vars, y ∉ W) ∧ x ∉ L.map Prod.fst) ∧
        Asgs.ok L (x :: W) = true := by
  simp [Asgs.ok, List.all_eq_true]

theorem Asgs.par_mem (s B : State) {x : String} {a : Arithmetic} :
    ∀ (L : Asgs) (W : List String), Asgs.ok L W = true →
      (x, a) ∈ L → Asgs.par s B L x = a.eval s
  | [], _, _, h => by simp at h
  | (z, b) :: L, W, hok, h => by
    rw [Asgs.ok_iff] at hok
    simp only [List.mem_cons, Prod.mk.injEq] at h
    simp only [Asgs.par, State.set]
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · have hx : x ≠ z := by
        intro e; subst e
        exact hok.1.2 (List.mem_map.2 ⟨_, h, rfl⟩)
      simp only [hx, ite_false]
      exact Asgs.par_mem s B L _ hok.2 h

-- In order = all at once, when
-- no value reads an earlier
-- target.
theorem Asgs.run_par : ∀ (L : Asgs) (W : List String) (s t : State),
    Asgs.ok L W = true → (∀ y, y ∉ W → t y = s y) →
      Asgs.run t L = Asgs.par s t L
  | [], _, _, _, _, _ => rfl
  | (x, a) :: L, W, s, t, hok, ht => by
    rw [Asgs.ok_iff] at hok
    obtain ⟨⟨ha, hx⟩, hL⟩ := hok
    have hv : a.eval t = a.eval s :=
      Arithmetic.eval_frame a (fun y hy => ht y (ha y hy))
    simp only [Asgs.run, Asgs.par]
    rw [Asgs.run_par L (x :: W) s _ hL ?_, hv, Asgs.par_set _ _ _ _ hx]
    intro y hy
    simp only [List.mem_cons, not_or] at hy
    simp only [State.set, hy.1, ite_false]
    exact ht y hy.2

theorem Command.asgs_exec : ∀ (c : Command) {L : Asgs} {s t : State},
    c.asgs = some L → Exec c s t → t = Asgs.run s L
  | .skip, L, s, t, hL, h => by
    simp only [Command.asgs, Option.some.injEq] at hL
    subst hL; cases h; rfl
  | .assign x a, L, s, t, hL, h => by
    simp only [Command.asgs, Option.some.injEq] at hL
    subst hL; cases h; rfl
  | .seq c1 c2, L, s, t, hL, h => by
    simp only [Command.asgs] at hL
    split at hL
    · rename_i l1 l2 h1 h2
      simp only [Option.some.injEq] at hL
      subst hL
      cases h with
      | seq _ s1 _ _ _ e1 e2 =>
        rw [Asgs.run_append, ← Command.asgs_exec c1 h1 e1]
        exact Command.asgs_exec c2 h2 e2
    · simp at hL
  | .ifte _ _ _, _, _, _, hL, _ => by simp [Command.asgs] at hL
  | .whil _ _, _, _, _, hL, _ => by simp [Command.asgs] at hL

theorem Asgs.exec_cmd (s : State) : ∀ L : Asgs,
    Exec (Asgs.cmd L) s (Asgs.run s L)
  | [] => Exec.skip s
  | [(x, a)] => by
    simp only [Asgs.cmd, Asgs.run]
    exact Exec.assign s x a
  | (x, a) :: y :: L => by
    simp only [Asgs.cmd]
    exact Exec.seq _ _ _ _ _ (Exec.assign s x a)
      (Asgs.exec_cmd _ (y :: L))

theorem Asgs.cmd_asgs : ∀ L : Asgs, (Asgs.cmd L).asgs = some L
  | [] => rfl
  | [(x, a)] => rfl
  | (x, a) :: y :: L => by
    simp only [Asgs.cmd, Command.asgs, Asgs.cmd_asgs (y :: L)]
    rfl

-- An accumulation x + e or
-- x - e.
theorem Arithmetic.acc_eval {x : String} (s : State) :
    ∀ {a e : Arithmetic} {p : Bool}, a.acc x = some (p, e) →
      a.eval s = if p then s x + e.eval s else s x - e.eval s := by
  intro a
  induction a with
  | add a e' iha _ =>
    intro e p h
    simp only [Arithmetic.acc] at h
    split at h
    · rename_i ha
      subst ha
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [Arithmetic.eval]
    · split at h
      · rename_i e1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := iha h1
        simp only [ite_true] at this
        simp only [Arithmetic.eval, this, ite_true, Nat.add_assoc]
      · simp at h
  | sub a e' iha _ =>
    intro e p h
    simp only [Arithmetic.acc] at h
    split at h
    · rename_i ha
      subst ha
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [Arithmetic.eval]
    · split at h
      · rename_i e1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := iha h1
        simp only [Bool.false_eq_true, ite_false] at this
        simp only [Arithmetic.eval, this, Bool.false_eq_true, ite_false,
          Nat.sub_sub]
      · simp at h
  | _ => intro e p h; simp [Arithmetic.acc] at h

-- Free of T: same value in
-- states that agree off T.
theorem Arithmetic.free_eval {T : List String} {a : Arithmetic}
    (h : a.free T = true) {s s1 : State}
    (hs : ∀ y, y ∉ T → s1 y = s y) : a.eval s1 = a.eval s := by
  simp only [Arithmetic.free, List.all_eq_true, decide_eq_true_eq] at h
  exact Arithmetic.eval_frame a (fun y hy => hs y (h y hy))

-- The count N and final value
-- f, one iteration in: s1 is s
-- after the body.
theorem Boolean.count_spec {i : String} {st N f : Arithmetic}
    {b : Boolean} (h : b.count i st = some (N, f)) {s s1 : State}
    (hb : b.eval s = true) (hi : s1 i = st.eval s)
    (hf : f.eval s1 = f.eval s) :
    1 ≤ N.eval s ∧
    (b.eval s1 = true → N.eval s1 + 1 = N.eval s) ∧
    (b.eval s1 = false → st.eval s = f.eval s ∧ N.eval s = 1) := by
  cases b with
  | not b =>
    cases b with
    | leq a c =>
      simp only [Boolean.count] at h
      split at h
      · rename_i hc
        obtain ⟨rfl, rfl⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Arithmetic.eval] at hi hf ⊢
        simp only [Boolean.eval, Arithmetic.eval, hi, hf] at hb ⊢
        by_cases h1 : a.eval s ≤ s i <;>
          by_cases h2 : a.eval s ≤ s i + 1 <;> simp_all <;> omega
      · split at h
        · rename_i hc
          obtain ⟨rfl, rfl⟩ := hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Arithmetic.eval] at hi hf ⊢
          simp only [Boolean.eval, Arithmetic.eval, hi, hf] at hb ⊢
          by_cases h1 : s i ≤ c.eval s <;>
            by_cases h2 : s i - 1 ≤ c.eval s <;> simp_all <;> omega
        · simp at h
    | _ => simp [Boolean.count] at h
  | leq a c =>
    simp only [Boolean.count] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Arithmetic.eval] at hi hf ⊢
      simp only [Boolean.eval, Arithmetic.eval] at hb ⊢
      have hc : c.eval s1 = c.eval s := by omega
      simp only [hi, hc]
      by_cases h1 : s i ≤ c.eval s <;>
        by_cases h2 : s i + 1 ≤ c.eval s <;> simp_all <;> omega
    · simp at h
  | _ => simp [Boolean.count] at h

-- One entry of close.
theorem Asgs.close_cons {T : List String} {N : Arithmetic}
    {x : String} {a : Arithmetic} {L Lo' : Asgs}
    (h : Asgs.close T N ((x, a) :: L) = some Lo') :
    ∃ a' L', Asgs.close T N L = some L' ∧ Lo' = (x, a') :: L' ∧
      (∀ s, N.eval s = 1 → a'.eval s = a.eval s) ∧
      (∀ s s1 : State, (∀ y, y ∉ T → s1 y = s y) →
        N.eval s1 + 1 = N.eval s → s1 x = a.eval s →
        a'.eval s1 = a'.eval s) := by
  simp only [Asgs.close] at h
  split at h
  · simp at h
  · rename_i L' hL
    split at h
    · rename_i e he
      split at h
      · rename_i hf
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨_, L', hL, rfl, ?_, ?_⟩
        · intro s hN
          have := Arithmetic.acc_eval s he
          simp only [ite_true] at this
          simp [Arithmetic.eval, this, hN]
        · intro s s1 hs hN hx
          have := Arithmetic.acc_eval s he
          simp only [ite_true] at this
          have he1 := Arithmetic.free_eval hf hs
          simp only [Arithmetic.eval, he1, hx, this]
          rw [← hN, Nat.mul_succ]
          omega
      · simp at h
    · rename_i e he
      split at h
      · rename_i hf
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨_, L', hL, rfl, ?_, ?_⟩
        · intro s hN
          have := Arithmetic.acc_eval s he
          simp only [Bool.false_eq_true, ite_false] at this
          simp [Arithmetic.eval, this, hN]
        · intro s s1 hs hN hx
          have := Arithmetic.acc_eval s he
          simp only [Bool.false_eq_true, ite_false] at this
          have he1 := Arithmetic.free_eval hf hs
          simp only [Arithmetic.eval, he1, hx, this]
          rw [← hN, Nat.mul_succ]
          omega
      · simp at h
    · split at h
      · rename_i hf
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨_, L', hL, rfl, ?_, ?_⟩
        · intro s _; rfl
        · intro s s1 hs _ _
          exact Arithmetic.free_eval hf hs
      · simp at h

theorem Asgs.close_fst {T : List String} {N : Arithmetic} :
    ∀ (L : Asgs) {L' : Asgs}, Asgs.close T N L = some L' →
      L'.map Prod.fst = L.map Prod.fst
  | [], L', h => by
    simp only [Asgs.close, Option.some.injEq] at h
    subst h; rfl
  | (x, a) :: L, _, h => by
    obtain ⟨a', L', hL, rfl, _, _⟩ := Asgs.close_cons h
    simp [Asgs.close_fst L hL]

-- One iteration left: the
-- closed values are the body's.
theorem Asgs.close_one {T : List String} {N : Arithmetic}
    {s : State} (hN : N.eval s = 1) (B : State) :
    ∀ (L : Asgs) {L' : Asgs}, Asgs.close T N L = some L' →
      Asgs.par s B L' = Asgs.par s B L
  | [], L', h => by
    simp only [Asgs.close, Option.some.injEq] at h
    subst h; rfl
  | (x, a) :: L, _, h => by
    obtain ⟨a', L', hL, rfl, h1, _⟩ := Asgs.close_cons h
    simp only [Asgs.par]
    rw [Asgs.close_one hN B L hL, h1 s hN]

-- After one iteration (s to
-- s1) the closed values stay.
theorem Asgs.close_step {T : List String} {N : Arithmetic}
    {s s1 : State} (hs : ∀ y, y ∉ T → s1 y = s y)
    (hN : N.eval s1 + 1 = N.eval s) :
    ∀ (L : Asgs) {L' : Asgs}, Asgs.close T N L = some L' →
      (∀ x a, (x, a) ∈ L → s1 x = a.eval s) →
      (L.map Prod.fst).Nodup →
      ∀ B1 B0 : State, (∀ y, y ∉ L.map Prod.fst → B1 y = B0 y) →
      Asgs.par s1 B1 L' = Asgs.par s B0 L'
  | [], L', h, _, _, B1, B0, hB => by
    simp only [Asgs.close, Option.some.injEq] at h
    subst h
    funext y
    exact hB y (by simp)
  | (x, a) :: L, _, h, hm, hnd, B1, B0, hB => by
    obtain ⟨a', L', hL, rfl, _, h2⟩ := Asgs.close_cons h
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hx' : x ∉ L'.map Prod.fst := by
      rw [Asgs.close_fst L hL]; exact hnd.1
    simp only [Asgs.par]
    rw [h2 s s1 hs hN (hm x a (by simp)),
      ← Asgs.par_set _ _ _ _ hx', ← Asgs.par_set _ _ _ _ hx']
    refine Asgs.close_step hs hN L hL
      (fun z b hz => hm z b (by simp [hz])) hnd.2 _ _ ?_
    intro y hy
    simp only [State.set]
    split
    · rfl
    · rename_i hyx
      exact hB y (by simp [hyx, hy])

theorem Asgs.ok_nodup : ∀ (L : Asgs) (W : List String),
    Asgs.ok L W = true → (L.map Prod.fst).Nodup
  | [], _, _ => List.nodup_nil
  | (x, a) :: L, W, h => by
    rw [Asgs.ok_iff] at h
    simp only [List.map_cons, List.nodup_cons]
    exact ⟨h.1.2, Asgs.ok_nodup L _ h.2⟩

-- What closeLoop checked.
theorem Command.closeLoop_spec {b : Boolean} {c R : Command}
    (h : Command.closeLoop b c = some R) :
    ∃ i st Lo N f Lo', c.asgs = some (Lo ++ [(i, st)]) ∧
      b.count i st = some (N, f) ∧
      Asgs.close (i :: Lo.map Prod.fst) N Lo = some Lo' ∧
      Asgs.ok (Lo ++ [(i, st)]) [] = true ∧
      Asgs.ok (Lo' ++ [(i, f)]) [] = true ∧
      f.free (i :: Lo.map Prod.fst) = true ∧
      R = ifte b (Asgs.cmd (Lo' ++ [(i, f)])) skip := by
  unfold Command.closeLoop at h
  split at h
  · rename_i i st Rv hc
    split at h
    · rename_i N f hb
      dsimp only at h
      split at h
      · rename_i Lo' hcl
        split at h
        · rename_i hok
          simp only [Option.some.injEq] at h
          obtain ⟨L, hL, hrev⟩ := Option.map_eq_some_iff.1 hc
          refine ⟨i, st, Rv.reverse, N, f, Lo', ?_, hb, hcl,
            hok.1, hok.2.1, hok.2.2, h.symm⟩
          rw [hL]
          have := congrArg List.reverse hrev
          simp only [List.reverse_reverse, List.reverse_cons] at this
          rw [this]
        · simp at h
      · simp at h
    · simp at h
  · simp at h

-- A closed loop keeps every
-- run.
theorem Command.exec_closeLoop {b : Boolean} {c R : Command}
    (hR : Command.closeLoop b c = some R) {s s' : State}
    (h : Exec (.whil b c) s s') : Exec R s s' := by
  obtain ⟨i, st, Lo, N, f, Lo', hc, hb, hcl, hok1, hok2, hf, rfl⟩ :=
    Command.closeLoop_spec hR
  have hbody : ∀ {t t1 : State}, Exec c t t1 →
      t1 = Asgs.par t t (Lo ++ [(i, st)]) := by
    intro t t1 e
    rw [Command.asgs_exec c hc e]
    exact Asgs.run_par _ [] t t hok1 (fun _ _ => rfl)
  have hrep : ∀ t : State, Exec (Asgs.cmd (Lo' ++ [(i, f)])) t
      (Asgs.par t t (Lo' ++ [(i, f)])) := by
    intro t
    rw [← Asgs.run_par _ [] t t hok2 (fun _ _ => rfl)]
    exact Asgs.exec_cmd t _
  have hrep' : ∀ {t t1 : State}, Exec (Asgs.cmd (Lo' ++ [(i, f)])) t t1 →
      t1 = Asgs.par t t (Lo' ++ [(i, f)]) := by
    intro t t1 e
    rw [Command.asgs_exec _ (Asgs.cmd_asgs _) e]
    exact Asgs.run_par _ [] t t hok2 (fun _ _ => rfl)
  have hnd := Asgs.ok_nodup _ _ hok1
  simp only [List.map_append, List.map_cons, List.map_nil] at hnd
  have hndLo : (Lo.map Prod.fst).Nodup := hnd.sublist (by simp)
  generalize hw : Command.whil b c = w at h
  induction h with
  | whileFalse s0 _ _ hb0 =>
    cases hw
    exact Exec.ifFalse _ _ _ _ _ hb0 (Exec.skip _)
  | whileTrue s0 s1 s2 _ _ hb0 e1 e2 _ ih2 =>
    cases hw
    have ih := ih2 rfl
    have hs1 := hbody e1
    have hT : ∀ y, y ∉ (i :: Lo.map Prod.fst) → s1 y = s0 y := by
      intro y hy
      rw [hs1]
      apply Asgs.par_out
      simp only [List.mem_cons, not_or] at hy
      simp [hy.1, hy.2]
    have hi : s1 i = st.eval s0 := by
      rw [hs1]; exact Asgs.par_mem _ _ _ _ hok1 (by simp)
    have hm : ∀ x a, (x, a) ∈ Lo → s1 x = a.eval s0 := by
      intro x a hx
      rw [hs1]; exact Asgs.par_mem _ _ _ _ hok1 (by simp [hx])
    have hf1 : f.eval s1 = f.eval s0 := Arithmetic.free_eval hf hT
    obtain ⟨_, hNt, hNf⟩ := Boolean.count_spec hb hb0 hi hf1
    apply Exec.ifTrue _ _ _ _ _ hb0
    cases hb1 : b.eval s1 with
    | false =>
      have hs2 : s2 = s1 := by
        cases e2 with
        | whileFalse => rfl
        | whileTrue _ _ _ _ _ hbt => simp_all
      subst hs2
      obtain ⟨hsf, hN⟩ := hNf hb1
      have hq : s2 = Asgs.par s0 s0 (Lo' ++ [(i, f)]) := by
        rw [hs1, Asgs.par_append, Asgs.par_append]
        simp only [Asgs.par]
        rw [hsf, Asgs.close_one hN _ Lo hcl]
      rw [hq]
      exact hrep s0
    | true =>
      cases ih with
      | ifTrue _ _ _ _ _ _ er =>
        have hq : Asgs.par s1 s1 (Lo' ++ [(i, f)])
            = Asgs.par s0 s0 (Lo' ++ [(i, f)]) := by
          rw [Asgs.par_append, Asgs.par_append]
          simp only [Asgs.par]
          apply Asgs.close_step hT (hNt hb1) Lo hcl hm hndLo
          intro y hy
          simp only [State.set]
          split
          · exact hf1
          · rename_i hyi
            exact hT y (by simp [hyi, hy])
        rw [hrep' er, hq]
        exact hrep s0
      | ifFalse _ _ _ _ _ hbf _ => simp_all
  | _ => cases hw

-- Every run of c is a run of
-- c.close.
theorem Command.exec_close {c : Command} {s s' : State}
    (h : Exec c s s') : Exec c.close s s' := by
  induction h with
  | skip s =>
    simp only [Command.close]; exact Exec.skip s
  | assign s x a =>
    simp only [Command.close]; exact Exec.assign s x a
  | seq s s1 s2 c1 c2 _ _ ih1 ih2 =>
    simp only [Command.close]
    exact Exec.seq _ _ _ _ _ ih1 ih2
  | ifTrue s s' b c1 c2 hb _ ih =>
    simp only [Command.close]
    exact Exec.ifTrue _ _ _ _ _ hb ih
  | ifFalse s s' b c1 c2 hb _ ih =>
    simp only [Command.close]
    exact Exec.ifFalse _ _ _ _ _ hb ih
  | whileFalse s b c hb =>
    simp only [Command.close]
    split
    · rename_i R hR
      exact Command.exec_closeLoop hR (Exec.whileFalse _ _ _ hb)
    · exact Exec.whileFalse _ _ _ hb
  | whileTrue s s1 s2 b c hb h1 h2 ih1 ih2 =>
    simp only [Command.close] at ih2 ⊢
    split
    · rename_i R hR
      exact Command.exec_closeLoop hR
        (Exec.whileTrue _ _ _ _ _ hb h1 h2)
    · rename_i hR
      simp only [hR] at ih2
      exact Exec.whileTrue _ _ _ _ _ hb ih1 ih2
