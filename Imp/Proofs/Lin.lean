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

theorem Arithmetic.quo_eval (s : State) (x : String) :
    ∀ (t q : Arithmetic), t.quo x = some q →
      t.eval s = s x * q.eval s := by
  intro t q h
  unfold Arithmetic.quo at h
  split at h
  · split at h
    · rename_i y h1
      subst h1
      cases h
      simp [Arithmetic.eval]
    · simp at h
  · split at h
    · rename_i y u h1
      subst h1
      cases h
      simp [Arithmetic.eval]
    · simp at h
  · split at h
    · rename_i u y _ h1
      subst h1
      cases h
      simp [Arithmetic.eval, Nat.mul_comm]
    · simp at h
  · simp at h

theorem Terms.part_ev (s : State) (x : String) :
    ∀ A : Terms, Terms.ev s A =
      s x * Terms.ev s (Terms.part x A).1 +
        Terms.ev s (Terms.part x A).2
  | [] => by simp [Terms.part, Terms.ev]
  | (t, k) :: L => by
    have ih := Terms.part_ev s x L
    simp only [Terms.part]
    split
    · rename_i q P R hq hp
      simp only [hp] at ih
      simp only [Terms.ev, Arithmetic.quo_eval s x t q hq, ih,
        Nat.mul_add]
      rw [Nat.mul_left_comm]
      omega
    · rename_i P R hq hp
      simp only [hp] at ih
      simp only [Terms.ev, ih]
      omega

theorem Terms.factor_eval (s : State) (A : Terms) (c : Nat)
    (x : String) :
    (Terms.factor A c x).eval s = Terms.ev s A + c := by
  unfold Terms.factor
  have h := Terms.part_ev s x A
  split
  rename_i P R hp
  rw [hp] at h
  simp only at h
  rw [fold_eval, mkAdd_eval, mkMul_eval, Terms.emit_eval,
    Terms.emit_eval, h]
  simp [Arithmetic.eval]
  omega

theorem Terms.pick_eval (s : State) (A : Terms) (c : Nat) :
    ∀ (xs : List String) (e : Arithmetic),
      e.eval s = Terms.ev s A + c →
      (Terms.pick A c xs e).eval s = Terms.ev s A + c
  | [], e, h => h
  | x :: xs, e, h => by
    simp only [Terms.pick]
    apply Terms.pick_eval s A c xs
    split
    · exact Terms.factor_eval s A c x
    · exact h

theorem Arithmetic.norm_eval (s : State) (a : Arithmetic) :
    a.norm.eval s = a.eval s := by
  unfold Arithmetic.norm
  dsimp only
  split
  · rw [Terms.pick_eval s _ _ _ _
      (by rw [fold_eval, Terms.emit_eval]), lin_eval, fold_eval]
  · rw [fold_eval]
