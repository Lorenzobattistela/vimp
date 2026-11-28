import Imp.Proofs.Correct

-- The locked specification.
-- This file states, in its own
-- words, what the compiler must
-- satisfy, and points at the
-- proof in Imp/Proofs.
--
-- If the proof's statement is
-- weakened or changed, this
-- file stops compiling. Never
-- edit it to make a proof fit.

-- If c takes s to s' (Exec),
-- then the compiled code, from
-- pc 0 and any stack st, ends
-- just past its last
-- instruction, with stack st
-- and store s'.
theorem Spec.compiler_correct
    (c : Command) (s s' : State)
    (st : List Nat) :
    Exec c s s' →
    Steps c.compile
      ⟨0, st, s⟩
      ⟨c.compile.length, st, s'⟩ :=
    fun h => Command.compile_correct h st
