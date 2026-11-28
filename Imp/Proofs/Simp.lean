import Imp.Source.Semantics
import Imp.Compiler.Simp
import Imp.Proofs.Fold

-- The simplifier keeps meaning:
-- conditions evaluate the same,
-- and every run of c is a run
-- of c.opt.

-- Writing x doesn't change an
-- expression that never reads x.
theorem Arithmetic.eval_set_of_reads
    (a : Arithmetic) (x : String) (v : Nat) (s : State)
    (h : a.reads x = false) :
    Arithmetic.eval (State.set s x v) a = Arithmetic.eval s a := by
  induction a with
  | num n => rfl
  | var y =>
    simp only [Arithmetic.reads, beq_eq_false_iff_ne] at h
    simp [Arithmetic.eval, State.set, Ne.symm h]
  | add a b iha ihb =>
    simp only [Arithmetic.reads, Bool.or_eq_false_iff] at h
    simp [Arithmetic.eval, iha h.1, ihb h.2]
  | sub a b iha ihb =>
    simp only [Arithmetic.reads, Bool.or_eq_false_iff] at h
    simp [Arithmetic.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    simp only [Arithmetic.reads, Bool.or_eq_false_iff] at h
    simp [Arithmetic.eval, iha h.1, ihb h.2]

-- Two writes to x: the last
-- one wins.
theorem State.set_set (s : State) (x : String) (v w : Nat) :
    State.set (State.set s x v) x w = State.set s x w := by
  funext y
  simp only [State.set]
  split <;> rfl

-- Writing x's own value back.
theorem State.set_self (s : State) (x : String) :
    State.set s x (s x) = s := by
  funext y
  simp only [State.set]
  split <;> simp_all

theorem Boolean.eval_mkNot (s : State) (b : Boolean) :
    Boolean.eval s b.mkNot = !Boolean.eval s b := by
  cases b <;> simp [Boolean.mkNot, Boolean.eval] <;> split <;> simp_all

theorem Boolean.eval_mkAnd (s : State) (a b : Boolean) :
    Boolean.eval s (Boolean.mkAnd a b) =
      (Boolean.eval s a && Boolean.eval s b) := by
  unfold Boolean.mkAnd
  split <;> simp [Boolean.eval]

theorem Boolean.eval_mkEq (s : State) (a b : Arithmetic) :
    Boolean.eval s (Boolean.mkEq a b) = Boolean.eval s (.eq a b) := by
  unfold Boolean.mkEq
  split
  · split <;> simp_all [Boolean.eval, Arithmetic.eval]
  · split <;> simp_all [Boolean.eval]

theorem Boolean.leq_true (s : State) (a b : Arithmetic) :
    Boolean.eval s (.leq a b) = true ↔ a.eval s ≤ b.eval s := by
  simp [Boolean.eval]

-- y * k ≤ b - y * j iff
-- y * (k + j) ≤ b, for k ≠ 0.
theorem Simp.mul_le_sub_iff {y k j b : Nat} (hk : k ≠ 0) :
    y * (k + j) ≤ b ↔ y * k ≤ b - y * j := by
  rw [Nat.mul_add]
  by_cases hy : y = 0
  · subst hy; simp
  · have : 1 ≤ y * k := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero hy hk)
    omega

theorem Arithmetic.leq_sub_base {s : State} {a b c : Arithmetic}
    (h : c.base = a.base ∧ a.coef ≠ 0) :
    a.base.eval s * (a.coef + c.coef) ≤ b.eval s ↔
      a.eval s ≤ b.eval s - c.eval s := by
  rw [Arithmetic.base_eval s a, Arithmetic.base_eval s c, h.1]
  exact Simp.mul_le_sub_iff h.2

theorem Boolean.eval_mkLeq (s : State) (a b : Arithmetic) :
    Boolean.eval s (Boolean.mkLeq a b) = Boolean.eval s (.leq a b) := by
  rw [Bool.eq_iff_iff, Boolean.leq_true]
  unfold Boolean.mkLeq
  split
  · split <;> simp_all [Boolean.eval, Arithmetic.eval]
  · simp [Boolean.eval, Arithmetic.eval]
  · split
    · simp_all
    · rw [Boolean.leq_true]; simp only [Arithmetic.eval]; omega
  · split
    · simp [Boolean.eval, Arithmetic.eval]; omega
    · rw [Boolean.leq_true]; simp only [Arithmetic.eval]; omega
  · split
    · simp [Boolean.eval, Arithmetic.eval]; omega
    · rw [Boolean.leq_true]; simp only [Arithmetic.eval]; omega
  · split
    · rename_i a' c' h
      rw [Boolean.leq_true, Arithmetic.mkMul_eval]
      simp only [Arithmetic.eval]
      rw [Arithmetic.base_eval s b, Arithmetic.base_eval s c', h,
        Nat.mul_add]
      omega
    · rw [Boolean.leq_true, Arithmetic.mkAdd_eval]
      simp only [Arithmetic.eval]
      omega
  · split
    · rename_i h
      rw [Boolean.leq_true]
      simp only [Arithmetic.eval]
      exact Arithmetic.leq_sub_base h
    · split
      · rename_i h
        simp only [Boolean.eval, true_iff]
        rw [h]
        exact Nat.le_refl _
      · exact Boolean.leq_true s _ _
  · split
    · rename_i h; subst h; simp [Boolean.eval]
    · exact Boolean.leq_true s _ _

-- Simplified conditions
-- evaluate the same.
theorem Boolean.eval_simp (s : State) (b : Boolean) :
    Boolean.eval s b.simp = Boolean.eval s b := by
  induction b with
  | tru => rfl
  | fal => rfl
  | eq a b =>
    simp only [Boolean.simp, Boolean.eval_mkEq]
    simp [Boolean.eval, Arithmetic.fold_eval]
  | leq a b =>
    simp only [Boolean.simp, Boolean.eval_mkLeq]
    simp [Boolean.eval, Arithmetic.fold_eval]
  | not b ih =>
    simp only [Boolean.simp, Boolean.eval_mkNot, ih]
    simp [Boolean.eval]
  | and a b iha ihb =>
    simp only [Boolean.simp, Boolean.eval_mkAnd, iha, ihb]
    simp [Boolean.eval]

theorem Command.exec_mkAssign {s : State} (x : String) (a : Arithmetic) :
    Exec (Command.mkAssign x a) s
      (State.set s x (Arithmetic.eval s a)) := by
  unfold Command.mkAssign
  split
  · subst a
    simp only [Arithmetic.eval, State.set_self]
    exact Exec.skip s
  · exact Exec.assign s x a

-- Writes of two variables
-- commute.
theorem State.set_swap (S : State) {x z : String} (v w : Nat)
    (h : x ≠ z) :
    State.set (State.set S x v) z w
      = State.set (State.set S z w) x v := by
  funext y
  simp only [State.set]
  by_cases hz : y = z
  · subst hz; simp [Ne.symm h]
  · simp [hz]

-- c writes x before reading
-- it: x's old value is unseen.
theorem Command.exec_over {x : String} {v : Nat} :
    ∀ {c : Command} {s t : State}, c.over x = true →
      Exec c (State.set s x v) t → Exec c s t
  | .assign y b, s, t, h, e => by
    simp only [Command.over, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨rfl, hr⟩ := h
    cases e
    rw [Arithmetic.eval_set_of_reads b x _ s hr, State.set_set]
    exact Exec.assign s x b
  | .seq (.assign y b) c2, s, t, h, e => by
    simp only [Command.over, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨hr, hy⟩ := h
    cases e with
    | seq _ s1 _ _ _ e1 e2 =>
      cases e1
      rw [Arithmetic.eval_set_of_reads b x _ s hr] at e2
      by_cases hxy : x = y
      · subst hxy
        rw [State.set_set] at e2
        exact Exec.seq _ _ _ _ _ (Exec.assign _ _ _) e2
      · have hc : c2.over x = true := by
          rcases hy with hy | hy
          · exact absurd hy hxy
          · exact hy
        rw [State.set_swap _ _ _ hxy] at e2
        exact Exec.seq _ _ _ _ _ (Exec.assign _ _ _)
          (Command.exec_over hc e2)
  | .seq .skip _, _, _, h, _ => by simp [Command.over] at h
  | .seq (.seq c1 c3) c2, s, t, h, e => by
    simp only [Command.over] at h
    cases e with
    | seq _ s1 _ _ _ e1 e2 =>
      exact Exec.seq _ _ _ _ _ (Command.exec_over h e1) e2
  | .seq (.ifte _ _ _) _, _, _, h, _ => by simp [Command.over] at h
  | .seq (.whil _ _) _, _, _, h, _ => by simp [Command.over] at h
  | .skip, _, _, h, _ => by simp [Command.over] at h
  | .ifte _ _ _, _, _, h, _ => by simp [Command.over] at h
  | .whil _ _, _, _, h, _ => by simp [Command.over] at h

theorem Command.exec_mkSeq {c1 c2 : Command} {s s1 s2 : State}
    (h1 : Exec c1 s s1) (h2 : Exec c2 s1 s2) :
    Exec (Command.mkSeq c1 c2) s s2 := by
  unfold Command.mkSeq
  split
  · cases h1; exact h2
  · cases h2; exact h1
  · split
    · rename_i hc
      cases h1
      exact Command.exec_over hc h2
    · exact Exec.seq _ _ _ _ _ h1 h2
  · exact Exec.seq _ _ _ _ _ h1 h2

theorem Command.exec_mkIf_true {b : Boolean} {c1 c2 : Command}
    {s s' : State}
    (hb : Boolean.eval s b = true) (h : Exec c1 s s') :
    Exec (Command.mkIf b c1 c2) s s' := by
  unfold Command.mkIf
  split
  · exact h
  · simp [Boolean.eval] at hb
  · exact Exec.ifTrue _ _ _ _ _ hb h

theorem Command.exec_mkIf_false {b : Boolean} {c1 c2 : Command}
    {s s' : State}
    (hb : Boolean.eval s b = false) (h : Exec c2 s s') :
    Exec (Command.mkIf b c1 c2) s s' := by
  unfold Command.mkIf
  split
  · simp [Boolean.eval] at hb
  · exact h
  · exact Exec.ifFalse _ _ _ _ _ hb h

theorem Command.exec_mkWhile_false {b : Boolean} {c : Command}
    {s : State}
    (hb : Boolean.eval s b = false) :
    Exec (Command.mkWhile b c) s s := by
  unfold Command.mkWhile
  split
  · exact Exec.skip s
  · exact Exec.whileFalse _ _ _ hb

theorem Command.exec_mkWhile_true {b : Boolean} {c : Command}
    {s s1 s2 : State}
    (hb : Boolean.eval s b = true) (h1 : Exec c s s1)
    (h2 : Exec (Command.mkWhile b c) s1 s2) :
    Exec (Command.mkWhile b c) s s2 := by
  unfold Command.mkWhile at *
  split
  · simp [Boolean.eval] at hb
  · split at h2
    · simp_all
    · exact Exec.whileTrue _ _ _ _ _ hb h1 h2

-- Every run of c is a run of
-- c.opt.
theorem Command.exec_opt {c : Command} {s s' : State}
    (h : Exec c s s') : Exec c.opt s s' := by
  induction h with
  | skip s => exact Exec.skip s
  | assign s x a =>
    have h := Command.exec_mkAssign (s := s) x a.fold
    rw [Arithmetic.fold_eval] at h
    exact h
  | seq s s1 s2 c1 c2 _ _ ih1 ih2 =>
    exact Command.exec_mkSeq ih1 ih2
  | ifTrue s s' b c1 c2 hb _ ih =>
    exact Command.exec_mkIf_true
      (by rw [Boolean.eval_simp]; exact hb) ih
  | ifFalse s s' b c1 c2 hb _ ih =>
    exact Command.exec_mkIf_false
      (by rw [Boolean.eval_simp]; exact hb) ih
  | whileFalse s b c hb =>
    exact Command.exec_mkWhile_false
      (by rw [Boolean.eval_simp]; exact hb)
  | whileTrue s s1 s2 b c hb _ _ ih1 ih2 =>
    exact Command.exec_mkWhile_true
      (by rw [Boolean.eval_simp]; exact hb) ih1 ih2
