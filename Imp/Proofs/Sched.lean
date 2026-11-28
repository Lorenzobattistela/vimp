import Imp.Source.Semantics
import Imp.Compiler.Sched
import Imp.Proofs.Lin

-- The check behind rescheduling:
-- the same sum of terms has the
-- same value.

open Arithmetic

theorem Terms.ev_erase (s : State) {p : Arithmetic × Nat} :
    ∀ {B : Terms}, p ∈ B →
      Terms.ev s B = p.2 * p.1.eval s + Terms.ev s (B.erase p)
  | [], h => by simp at h
  | q :: B, h => by
    by_cases e : q = p
    · subst e
      simp [Terms.ev]
    · have hb : (q == p) = false := by simpa using e
      have hp : p ∈ B := by
        simp only [List.mem_cons] at h
        rcases h with h | h
        · exact absurd h.symm e
        · exact h
      rw [List.erase_cons, hb]
      obtain ⟨t, k⟩ := q
      simp only [Bool.false_eq_true, ite_false, Terms.ev]
      rw [Terms.ev_erase s hp]
      omega

theorem Terms.same_ev (s : State) :
    ∀ (A B : Terms), Terms.same A B = true →
      Terms.ev s A = Terms.ev s B
  | [], B, h => by
    simp only [Terms.same, List.isEmpty_iff] at h
    subst h; rfl
  | p :: A, B, h => by
    simp only [Terms.same, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Terms.ev_erase s h.1, ← Terms.same_ev s A _ h.2]
    obtain ⟨t, k⟩ := p
    simp [Terms.ev]

theorem Arithmetic.same_eval {a b : Arithmetic} (s : State)
    (h : a.same b = true) : a.eval s = b.eval s := by
  simp only [Arithmetic.same, Bool.and_eq_true, beq_iff_eq] at h
  rw [← Arithmetic.lin_eval s a, ← Arithmetic.lin_eval s b,
    Terms.same_ev s _ _ h.2, h.1]
