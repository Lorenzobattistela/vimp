import Imp.Source.Semantics
import Imp.Compiler.Fold

-- Folding keeps the value.

open Arithmetic

theorem Arithmetic.mkAdd_eval
    (s : State) (a b : Arithmetic) :
    (mkAdd a b).eval s =
      a.eval s + b.eval s := by
  unfold mkAdd
  split <;> simp_all [Arithmetic.eval] <;> omega

theorem Arithmetic.base_eval (s : State) (a : Arithmetic) :
    a.eval s = a.base.eval s * a.coef := by
  cases a with
  | mul y k => cases k <;> simp [base, coef, Arithmetic.eval]
  | _ => simp [base, coef]

theorem Arithmetic.subSub_eval (s : State) (x y b : Arithmetic) :
    (subSub x y b).eval s = x.eval s - y.eval s - b.eval s := by
  unfold subSub
  split
  · rename_i h
    rw [base_eval s y, base_eval s b, ← h]
    simp only [Arithmetic.eval, Nat.mul_add]
    omega
  · split
    · rename_i h
      rw [← h]
      simp [Arithmetic.eval]
    · rfl

theorem Arithmetic.mkSub_eval
    (s : State) (a b : Arithmetic) :
    (mkSub a b).eval s =
      a.eval s - b.eval s := by
  unfold mkSub
  split
  all_goals (try split)
  all_goals (try split)
  all_goals simp_all [Arithmetic.eval, mkAdd_eval, subSub_eval]
  all_goals omega

theorem Arithmetic.mkMul_eval
    (s : State) (a b : Arithmetic) :
    (mkMul a b).eval s =
      a.eval s * b.eval s := by
  unfold mkMul
  split <;> simp_all [Arithmetic.eval,
    Nat.mul_assoc]

theorem Arithmetic.fold_eval
    (s : State) (a : Arithmetic) :
    a.fold.eval s = a.eval s := by
  induction a with
  | num n => rfl
  | var x => rfl
  | add a b iha ihb =>
    simp [fold, mkAdd_eval, iha, ihb,
      Arithmetic.eval]
  | sub a b iha ihb =>
    simp [fold, mkSub_eval, iha, ihb,
      Arithmetic.eval]
  | mul a b iha ihb =>
    simp [fold, mkMul_eval, iha, ihb,
      Arithmetic.eval]
