import Imp.Source.Syntax
import Imp.Machine.Syntax
import Imp.Compiler.Simp
import Imp.Compiler.Peel
import Imp.Compiler.Facts
import Imp.Compiler.Close
import Imp.Compiler.Split
import Imp.Compiler.Unroll
import Imp.Compiler.Lil
import Imp.Compiler.Prop
import Imp.Compiler.Band
import Imp.Compiler.Sink
import Imp.Compiler.Thread
import Imp.Compiler.Tif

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
def Arithmetic.emit : Arithmetic → List MachineInstruction
  -- num n:
  --   C(n) = [ldn n]
  | num n => [ldn n]

  -- var x:
  --   C(x) = [ldv x]
  | var x => [ldv x]

  -- add a b:
  --   C(a + b) =
  --     C(a) ++ C(b) ++ [add]
  | add a b => a.emit ++ b.emit ++ [MachineInstruction.add]


  -- sub a b:
  --   C(a - b) =
  --     C(a) ++ C(b) ++ [sub]
  | sub a b => a.emit ++ b.emit ++ [MachineInstruction.sub]

  -- mul a b:
  --   C(a * b) =
  --     C(a) ++ C(b) ++ [mul]
  | mul a b => a.emit ++ b.emit ++ [MachineInstruction.mul]

-- C(a) = emit (fold a): fold
-- constants and identities
-- first, then emit the code.
def Arithmetic.compile (a : Arithmetic) : List MachineInstruction :=
    a.fold.emit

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

-- Constant conditions: K(b).
-- K(b) = some v when b has the
-- value v in every store,
-- found from its shape alone.
-- Otherwise none.
def Boolean.const : Boolean → Option Bool
    | tru => some true
    | fal => some false
    | eq _ _ => none
    | leq _ _ => none
    | not a =>
        match a.const with
        | some v => some (!v)
        | none => none
    | and a b =>
        match a.const, b.const with
        | some false, _ => some false
        | _, some false => some false
        | some true, some true => some true
        | _, _ => none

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
def Command.emit : Command → List MachineInstruction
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
        c1.emit ++ c2.emit

    -- ifte b c₁ c₂, K(b) = v:
    --   C(c₁) if v, else C(c₂).
    --
    -- ifte b c₁ c₂, C₂ empty:
    --   B(b, false, |C₁|) ++ C₁
    -- b false: B jumps over C₁.
    -- No jmp needed at all.
    --
    -- ifte b c₁ c₂, C₁ empty:
    --   B(b, true, |C₂|) ++ C₂
    -- b true: B jumps over C₂.
    --
    -- ifte b c₁ c₂, otherwise:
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
        let C1 := c1.emit
        let C2 := c2.emit
        match b.const with
        | some true => C1
        | some false => C2
        | none =>
            if C2.length = 0 then
                Boolean.compile b false C1.length
                ++ C1
            else if C1.length = 0 then
                Boolean.compile b true C2.length
                ++ C2
            else
                Boolean.compile b false (C1.length + 1)
                ++ C1
                ++ [jmp (C2.length + 1)]
                ++ C2

    -- whil b c, K(b) = false:
    --   C = [] (body never runs).
    --
    -- whil b c (test at bottom):
    --   Cb = C(c)
    --   n  = |B(b, true, 0)|
    --   (|B| does not depend on
    --   its k, so n = |Bt|.)
    --   Bf = B(b, false, |Cb| + n)
    --   Bt = B(b, true, -(|Cb|+n))
    --   Bf ++ Cb ++ Bt
    -- Bf: b false on entry, jump
    -- past the end.
    -- Bt: b true, jump back to
    -- the start of Cb; b false,
    -- fall out the end.
    -- Each iteration runs Cb and
    -- one test, no extra jmp.
    | whil b c =>
        match b.const with
        | some false => []
        | _ =>
            let Cb := c.emit
            let n := (Boolean.compile b true 0).length
            let Bt := Boolean.compile b true (-(Cb.length + n))
            let Bf := Boolean.compile b false (Cb.length + n)
            Bf ++ Cb ++ Bt

-- The compiler: simplify the
-- source (Command.opt), split
-- loops of one if into loops in
-- a loop (Command.lil), close
-- counting loops
-- (Command.close), then
-- propagate constants and peel
-- loops (Command.cprop),
-- simplify, close loops the
-- peeling made closable, guard
-- equality tests in loops with
-- ranges (Command.band), split
-- loops on tests that settle
-- (Command.split), simplify,
-- close the loops that made
-- closable, use facts from
-- conditions (Command.facts),
-- thread ifs (Command.tifs),
-- simplify, propagate constants
-- again, simplify, close loops,
-- thread ifs, simplify, unroll
-- loops of assignments
-- (Command.unroll), simplify,
-- thread ifs, simplify,
-- propagate constants into the
-- unrolled code without
-- peeling (Command.kprop),
-- simplify, split again (tests
-- the unrolled loops never
-- change leave them), simplify,
-- sink assignments
-- into the ifs after them
-- (Command.sink), simplify,
-- split once more (sinking and
-- threading show new tests
-- that settle), simplify,
-- thread ifs, simplify, then
-- 3 rounds of
-- polish, and emit. Last, jumps
-- that land on a jmp go
-- straight to its target
-- (Thread.pass, 8 times).

-- n rounds of: propagate
-- constants (peeling loops whose
-- test they simplify), simplify,
-- sink assignments, simplify,
-- thread ifs, simplify.
-- Sinking puts known values in
-- front of ifs and loops, so
-- the next round knows more.
def Command.polish : Nat → Command → Command
    | 0, c => c
    | n + 1, c => polish n c.kprop.opt.ra.sink.opt.tifs.opt

def Command.compile (c : Command) : List MachineInstruction :=
    Thread.iter 8
        (Command.polish 3
          c.opt.lil.close.cprop.opt.close.band.split.opt.close.facts.tifs.opt.cprop.opt.close.tifs.opt.unroll.opt.tifs.opt.kprop.opt.split.opt.ra.sink.opt.split.opt.tifs.opt).emit
