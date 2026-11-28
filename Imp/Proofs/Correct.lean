import Imp.Source.Semantics
import Imp.Compiler.Compile
import Imp.Proofs.Steps

-- Compiler correctness.

-- 3. Arithmetic correctness.
-- C(a), from pc 0 and stack st,
-- ends just past its code with
-- the value of a pushed on st.
-- Store unchanged.
theorem Arithmetic.compile_correct
    (a : Arithmetic)
    (st : List Nat) (s : State) :
    Steps a.compile
      ⟨0, st, s⟩
      ⟨a.compile.length,
       Arithmetic.eval s a :: st, s⟩ := by
  sorry

-- 4. Boolean correctness.
-- B(b, f, k), from pc 0, ends at
--   |B| + k  if eval b = f
--   |B|      otherwise
-- Stack and store unchanged.
theorem Boolean.compile_correct
    (b : Boolean) (f : Bool) (k : Int)
    (st : List Nat) (s : State) :
    Steps (b.compile f k)
      ⟨0, st, s⟩
      ⟨(b.compile f k).length +
         (if Boolean.eval s b = f
          then k else 0),
       st, s⟩ := by
  sorry

-- 5. Command correctness.
-- The main theorem.
-- If c takes s to s' (Exec),
-- C(c), from pc 0, ends just past
-- its code with the stack as it
-- was and store s'.
-- Prove it by induction on the
-- Exec derivation h, not on c.
theorem Command.compile_correct
    {c : Command} {s s' : State}
    (h : Exec c s s')
    (st : List Nat) :
    Steps c.compile
      ⟨0, st, s⟩
      ⟨c.compile.length, st, s'⟩ := by
  sorry
