import Imp.Machine.Semantics

-- General facts about Steps.

-- 1. Steps is transitive.
-- If p takes a to b, and b to c,
-- then p takes a to c.
-- Used to glue runs together:
-- "run C₁, then run C₂".
theorem Steps.trans
    {p : List MachineInstruction}
    {a b c : Config} :
    Steps p a b →
    Steps p b c →
    Steps p a c := by
  intro h1 h2
  induction h1 with
  | refl => exact h2
  | step a a1 b hs _ ih =>
    exact Steps.step _ a a1 c hs (ih h2)

-- Helper: a fetch that succeeds
-- in code succeeds at the
-- shifted pc in P₁ ++ code ++ P₂.
theorem steps_fetch_embed
    {code : List MachineInstruction}
    {pc : Int} {i : MachineInstruction}
    (P₁ P₂ : List MachineInstruction)
    (h : fetch pc code = some i) :
    fetch (pc + P₁.length) (P₁ ++ code ++ P₂)
      = some i := by
  unfold fetch at *
  split at h
  · cases h
  · have hlt : pc.toNat < code.length := by
      rcases List.getElem?_eq_some_iff.mp h with ⟨hl, _⟩
      exact hl
    have hnn : ¬ (pc + (P₁.length : Int) < 0) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnn)]
    have e : (pc + (P₁.length : Int)).toNat
        = P₁.length + pc.toNat := by omega
    rw [e, List.append_assoc,
      List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left hlt]
    exact h

-- Helper: one step of code is
-- one shifted step of the
-- bigger program.
theorem steps_step_embed
    {code : List MachineInstruction}
    {c c' : Config}
    (P₁ P₂ : List MachineInstruction)
    (h : step code c = some c') :
    step (P₁ ++ code ++ P₂)
      { c with pc := c.pc + P₁.length }
      = some { c' with pc := c'.pc + P₁.length } := by
  cases hf : fetch c.pc code with
  | none =>
    simp [step, hf] at h
  | some i =>
    have hf' := steps_fetch_embed P₁ P₂ hf
    rcases c with ⟨pc, st, σ⟩
    simp only at hf hf'
    unfold step at h ⊢
    simp only [hf] at h
    simp only [hf']
    cases i <;> rcases st with _ | ⟨y, _ | ⟨x, st⟩⟩ <;>
      simp at h <;> subst h <;>
      simp [offset] <;>
      first | omega | (split <;> omega)

-- 2. Code inside a bigger program.
-- If code alone takes c to c',
-- then inside P₁ ++ code ++ P₂
-- it does the same run, with pc
-- shifted by |P₁| at both ends.
-- Stack and store unchanged.
-- Works because jumps are
-- relative: the shift doesn't
-- change any offset.
theorem Steps.embed
    {code : List MachineInstruction}
    {c c' : Config}
    (P₁ P₂ : List MachineInstruction) :
    Steps code c c' →
    Steps (P₁ ++ code ++ P₂)
      { c with pc := c.pc + P₁.length }
      { c' with pc := c'.pc + P₁.length } := by
  intro h
  induction h with
  | refl => exact Steps.refl _ _
  | step a a1 b hs _ ih =>
    exact Steps.step _ _ _ _
      (steps_step_embed P₁ P₂ hs) ih
