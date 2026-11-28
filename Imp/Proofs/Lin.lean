import Imp.Source.Semantics
import Imp.Compiler.Lin
import Imp.Proofs.Fold

-- The sum form keeps the value.

open Arithmetic

-- Value of a list of terms.
def Terms.ev (s : State) : Terms → Nat
    | [] => 0
    | (t, k) :: L => k * t.eval s + Terms.ev s L

theorem Terms.ev_add1 (s : State) (t : Arithmetic) (k : Nat) :
    ∀ L : Terms, Terms.ev s (Terms.add1 t k L) =
      k * t.eval s + Terms.ev s L
  | [] => by simp [Terms.add1, Terms.ev]
  | (u, j) :: L => by
    simp only [Terms.add1]
    split
    · rename_i h
      subst h
      simp only [Terms.ev, Nat.add_mul]
      omega
    · simp only [Terms.ev, Terms.ev_add1 s t k L]
      omega

theorem Terms.ev_plus (s : State) :
    ∀ A B : Terms, Terms.ev s (Terms.plus A B) =
      Terms.ev s A + Terms.ev s B
  | [], B => by simp [Terms.plus, Terms.ev]
  | (t, k) :: A, B => by
    simp only [Terms.plus, Terms.ev_add1, Terms.ev_plus s A B,
      Terms.ev]
    omega

theorem Terms.ev_map (s : State) (c : Nat) :
    ∀ A : Terms, Terms.ev s (A.map fun p => (p.1, c * p.2)) =
      c * Terms.ev s A
  | [] => by simp [Terms.ev]
  | (t, k) :: A => by
    simp only [List.map_cons, Terms.ev, Terms.ev_map s c A,
      Nat.mul_add, Nat.mul_assoc]

theorem Terms.ev_scale (s : State) (c : Nat) (A : Terms) :
    Terms.ev s (Terms.scale c A) = c * Terms.ev s A := by
  unfold Terms.scale
  split
  · rename_i h; subst h; simp [Terms.ev]
  · exact Terms.ev_map s c A

theorem Terms.ev_mul1 (s : State) (t : Arithmetic) (k : Nat) :
    ∀ B : Terms, Terms.ev s (Terms.mul1 t k B) =
      k * t.eval s * Terms.ev s B
  | [] => by simp [Terms.mul1, Terms.ev]
  | (u, j) :: B => by
    simp only [Terms.mul1, Terms.ev, Terms.ev_mul1 s t k B,
      Arithmetic.eval, Nat.mul_add]
    congr 1
    simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem Terms.ev_times (s : State) :
    ∀ A B : Terms, Terms.ev s (Terms.times A B) =
      Terms.ev s A * Terms.ev s B
  | [], B => by simp [Terms.times, Terms.ev]
  | (t, k) :: A, B => by
    simp only [Terms.times, Terms.ev_plus, Terms.ev_mul1,
      Terms.ev_times s A B, Terms.ev, Nat.add_mul]

theorem Arithmetic.lin_eval (s : State) (a : Arithmetic) :
    Terms.ev s a.lin.1 + a.lin.2 = a.eval s := by
  induction a with
  | num n => simp [Arithmetic.lin, Terms.ev, Arithmetic.eval]
  | var x => simp [Arithmetic.lin, Terms.ev, Arithmetic.eval]
  | sub a b => simp [Arithmetic.lin, Terms.ev, Arithmetic.eval]
  | add a b iha ihb =>
    simp only [Arithmetic.lin, Terms.ev_plus, Arithmetic.eval,
      ← iha, ← ihb]
    omega
  | mul a b iha ihb =>
    simp only [Arithmetic.lin, Terms.ev_plus, Terms.ev_times,
      Terms.ev_scale, Arithmetic.eval, ← iha, ← ihb]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm]
    omega

theorem Terms.emit_eval (s : State) :
    ∀ (L : Terms) (c : Nat),
      (Terms.emit L c).eval s = Terms.ev s L + c
  | [], c => by simp [Terms.emit, Terms.ev, Arithmetic.eval]
  | (t, k) :: L, c => by
    simp only [Terms.emit, mkAdd_eval, mkMul_eval,
      Terms.emit_eval s L c, Terms.ev, Arithmetic.eval]
    rw [Nat.mul_comm (t.eval s) k]
    omega

theorem Arithmetic.norm_eval (s : State) (a : Arithmetic) :
    a.norm.eval s = a.eval s := by
  unfold Arithmetic.norm
  dsimp only
  split
  · rw [fold_eval, Terms.emit_eval, lin_eval, fold_eval]
  · rw [fold_eval]
