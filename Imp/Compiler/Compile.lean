import Imp.Source.Syntax
import Imp.Machine.Syntax

-- The compiler: IMP to machine
-- code.

open MachineInstruction

-- Compiling arithmetic.
-- C(a) is the code for a.
-- Running C(a) from stack st
-- ends with stack
--   (eval a σ) :: st
-- and pc just past the code.
-- Store is never changed.
def Arithmetic.compile : Arithmetic → List MachineInstruction
  -- num n:
  --   C(n) = [ldn n]
  | num n => [ldn n]

  -- var x:
  --   C(x) = [ldv x]
  | var x => [ldv x]

  -- add a b:
  --   C(a + b) =
  --     C(a) ++ C(b) ++ [add]
  | add a b => a.compile ++ b.compile ++ [MachineInstruction.add]


  -- sub a b:
  --   C(a - b) =
  --     C(a) ++ C(b) ++ [sub]
  | sub a b => a.compile ++ b.compile ++ [MachineInstruction.sub]

  -- mul a b:
  --   C(a * b) =
  --     C(a) ++ C(b) ++ [mul]
  | mul a b => a.compile ++ b.compile ++ [MachineInstruction.mul]

-- Compiling booleans: B(b, f, k)
-- Let E = the position just past
-- the code of B(b, f, k).
-- If eval b = f: jump to E + k.
-- Otherwise: fall through to E.
-- Stack and store end unchanged.
--
-- k counts from the END of the
-- code. Your jumps count from the
-- jump instruction itself
-- (pc := pc + k). A jump that is
-- the last instruction sits at
-- E - 1, so to reach E + k it
-- needs offset k + 1.
--
-- |X| = length of the code X.
def Boolean.compile : Boolean → Bool → Int → List MachineInstruction
    -- tru:
    --   B(true, f, k) =
    --     [jmp (k+1)] if f = true
    --     []          if f = false
    | tru, f, k =>
        if f
        then [jmp (k+1)]
        else []

    -- fal:
    --   B(false, f, k) =
    --     [jmp (k+1)] if f = false
    --     []          if f = true
    | fal, f, k =>
        if f
        then []
        else [jmp (k+1)]

    -- eq a b:
    --   B(a = b, f, k) =
    --     C(a) ++ C(b) ++ [J]
    --   J = jeq (k+1) if f = true
    --   J = jne (k+1) if f = false
    | eq a b, f, k =>
        let J := if f
            then [jeq (k+1)]
            else [jne (k+1)]
        a.compile ++ b.compile ++ J

    -- leq a b:
    --   B(a ≤ b, f, k) =
    --     C(a) ++ C(b) ++ [J]
    --   J = jle (k+1) if f = true
    --   J = jgt (k+1) if f = false
    | leq a b, f, k =>
        let J := if f
                then [jle (k+1)]
                else [jgt (k+1)]
        a.compile ++ b.compile ++ J

    -- not a:
    --   B(¬a, f, k) = B(a, !f, k)
    | not a, f, k =>
        compile a (!f) k

    -- and a b, with f = false
    -- (jump if a ∧ b is false):
    --   B₂ = B(b, false, k)
    --   B₁ = B(a, false, |B₂| + k)
    --   result: B₁ ++ B₂
    -- a false: B₁ jumps over B₂
    -- straight to the target.
    --
    -- and a b, with f = true
    -- (jump if a ∧ b is true):
    --   B₂ = B(b, true, k)
    --   B₁ = B(a, false, |B₂|)
    --   result: B₁ ++ B₂
    -- a false: B₁ skips B₂ and
    -- falls out the end (no jump).
    | and a b, false, k =>
        let B2 := compile b false k
        let B1 := compile a false (B2.length + k)
        B1 ++ B2

    | and a b, true, k =>
        let B2 := compile b true k
        let B1 := compile a false (B2.length)
        B1 ++ B2

-- Compiling commands: C(c)
-- If Exec c σ σ', then running
-- C(c) from (0, st, σ) ends at
--   (|C(c)|, st, σ')
-- pc just past the code, stack
-- unchanged, store = σ'.
--
-- |X| = length of the code X.
-- Lengths are Nat, offsets are
-- Int: the backwards jump in
-- while needs a negative one.
def Command.compile : Command → List MachineInstruction
    -- skip:
    --   C(skip) = []
    | skip => []

    -- assign x a:
    --   C(x := a) =
    --     C(a) ++ [str x]
    | assign x a =>
        a.compile ++ [str x]

    -- seq c₁ c₂:
    --   C(c₁ ; c₂) =
    --     C(c₁) ++ C(c₂)
    | seq c1 c2 =>
        c1.compile ++ c2.compile

    -- ifte b c₁ c₂:
    --   C₁ = C(c₁), C₂ = C(c₂)
    --   B(b, false, |C₁| + 1)
    --   ++ C₁
    --   ++ [jmp (|C₂| + 1)]
    --   ++ C₂
    -- b false: B jumps over C₁
    -- and the jmp, into C₂.
    -- b true: run C₁, then jmp
    -- over C₂ to the end.
    | ifte b c1 c2 =>
        let C1 := c1.compile
        let C2 := c2.compile
        Boolean.compile b false (C1.length + 1)
        ++ C1
        ++ [jmp (C2.length + 1)]
        ++ C2

    -- whil b c:
    --   Cb = C(c)
    --   Bb = B(b, false, |Cb| + 1)
    --   Bb
    --   ++ Cb
    --   ++ [jmp (-(|Bb| + |Cb|))]
    -- b false: Bb jumps over Cb
    -- and the jmp: loop exits.
    -- b true: run Cb, then jmp
    -- back to the start of Bb.
    | whil b c =>
        let Cb := c.compile
        let Bb := Boolean.compile b false (Cb.length + 1)
        Bb
        ++ Cb
        ++ [jmp (-(Bb.length + Cb.length))]
