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
  sorry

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
  sorry
