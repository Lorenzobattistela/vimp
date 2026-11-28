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

theorem Arithmetic.mkSub_eval
    (s : State) (a b : Arithmetic) :
    (mkSub a b).eval s =
      a.eval s - b.eval s := by
  unfold mkSub
  split
  all_goals (try split)
  all_goals (try split)
  all_goals simp_all [Arithmetic.eval, mkAdd_eval]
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
