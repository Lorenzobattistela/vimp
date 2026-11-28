import Imp.Source.Syntax
import Imp.Machine.Syntax
import Imp.Compiler.Peel
import Imp.Compiler.Simp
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

-- Loop code: W(b, b₀, Cb, L).
-- b₀ is the entry test: it has
-- the value of b whenever the
-- loop is entered (b folded
-- with what is known there).
--   n  = |B(b, true, 0)|
--   (|B| does not depend on
--   its k.)
--
-- No last if (L = none):
--   Bf = B(b₀, false, |Cb| + n)
--   Bt = B(b, true, -(|Cb|+n))
--   Bf ++ Cb ++ Bt
-- Bf: b false on entry, jump
-- past the end.
-- Bt: b true, jump back to
-- the start of Cb; b false,
-- fall out the end.
-- Each iteration runs Cb and
-- one test, no extra jmp.
--
-- Last if (P, e, X, Y): the
-- jmp after X would only go to
-- the test, so put a copy of
-- the test there instead:
--   E   = B(e, false, |X|+n+1)
--   m   = |P| + |E| + |X| + n
--   Bt₁ = B(b, true, -m)
--   J   = jmp (|Y| + n + 1)
--   Bt₂ = B(b, true,
--           -(m + 1 + |Y| + n))
--   Bf  = B(b₀, false,
--           m + 1 + |Y| + n)
--   Bf ++ P ++ E ++ X ++ Bt₁
--   ++ [J] ++ Y ++ Bt₂
-- Bt₁ and Bt₂ jump back to P.
-- J runs only when the loop
-- ends after X.
def Command.loopCode (b b0 : Boolean)
    (Cb : List MachineInstruction) :
    Option (List MachineInstruction × Boolean ×
        List MachineInstruction × List MachineInstruction)
    → List MachineInstruction
    | none =>
        let n := (Boolean.compile b true 0).length
        let Bt := Boolean.compile b true (-(Cb.length + n))
        let Bf := Boolean.compile b0 false (Cb.length + n)
        Bf ++ Cb ++ Bt
    | some (P, e, X, Y) =>
        let n := (Boolean.compile b true 0).length
        let E := Boolean.compile e false (X.length + n + 1)
        let m : Int := P.length + E.length + X.length + n
        let Bt1 := Boolean.compile b true (-m)
        let Bt2 := Boolean.compile b true
            (-(m + 1 + Y.length + n))
        let Bf := Boolean.compile b0 false
            (m + 1 + Y.length + n)
        Bf ++ P ++ E ++ X ++ Bt1
        ++ [jmp (Y.length + n + 1)] ++ Y ++ Bt2

-- Values the facts F give: x
-- with x = n in F.
def Facts.val : List Boolean → Env
    | [], _ => none
    | Boolean.eq (Arithmetic.var y) (Arithmetic.num n) :: F, x =>
        if y = x then some n else Facts.val F x
    | _ :: F, x => Facts.val F x

-- A test under facts F: T(F, b).
-- Known values put in, folded,
-- then comparisons F decides
-- made tru / fal.
def Boolean.test (F : List Boolean) (b : Boolean) : Boolean :=
    ((b.subst (Facts.val F)).simp).dec F

-- Compiling commands: G(ρ, c)
-- ρ: facts (Facts.lean) known
-- to hold when c starts.
-- If Exec c σ σ' and ρ holds
-- in σ, then running G(ρ, c)
-- from (0, st, σ) ends at
--   (|G(ρ, c)|, st, σ')
-- pc just past the code, stack
-- unchanged, store = σ'.
--
-- |X| = length of the code X.
-- Lengths are Nat, offsets are
-- Int: the backwards jump in
-- while needs a negative one.
mutual
def Command.gen (r : List Boolean) : Command → List MachineInstruction
    -- skip:
    --   G(ρ, skip) = []
    | skip => []

    -- assign x a:
    --   G(ρ, x := a) =
    --     C(a) ++ [str x]
    | assign x a =>
        a.compile ++ [str x]

    -- seq c₁ c₂:
    --   G(ρ, c₁ ; c₂) =
    --     G(ρ, c₁) ++ G(ρ₁, c₂)
    --   ρ₁ = Command.post ρ c₁
    | seq c1 c2 =>
        c1.gen r ++ c2.gen (c1.post r)

    -- ifte b c₁ c₂:
    --   b' = T(ρ, b) is the test.
    --   ρ₁ = ρ ++ what b true
    --   teaches, ρ₂ = ρ ++ what b
    --   false teaches.
    --
    -- K(b') = v:
    --   C₁ if v, else C₂.
    --
    -- C₂ empty:
    --   B(b', false, |C₁|) ++ C₁
    -- b' false: B jumps over C₁.
    -- No jmp needed at all.
    --
    -- C₁ empty:
    --   B(b', true, |C₂|) ++ C₂
    -- b' true: B jumps over C₂.
    --
    -- otherwise:
    --   C₁ = G(ρ₁, c₁)
    --   C₂ = G(ρ₂, c₂)
    --   B(b', false, |C₁| + 1)
    --   ++ C₁
    --   ++ [jmp (|C₂| + 1)]
    --   ++ C₂
    -- b' false: B jumps over C₁
    -- and the jmp, into C₂.
    -- b' true: run C₁, then jmp
    -- over C₂ to the end.
    | ifte b c1 c2 =>
        let b' := Boolean.test r b
        let C1 := c1.gen (r ++ b.learn true)
        let C2 := c2.gen (r ++ b.learn false)
        match b'.const with
        | some true => C1
        | some false => C2
        | none =>
            if C2.length = 0 then
                Boolean.compile b' false C1.length
                ++ C1
            else if C1.length = 0 then
                Boolean.compile b' true C2.length
                ++ C2
            else
                Boolean.compile b' false (C1.length + 1)
                ++ C1
                ++ [jmp (C2.length + 1)]
                ++ C2

    -- whil b c:
    --   b₀ = T(ρ, b), entry test
    --   (tru when ρ decides b:
    --   then no entry test, the
    --   body runs first)
    --   ρ' = ρ without facts the
    --   body may change; it holds
    --   at every pass.
    -- K(b₀) = false:
    --   [] (body never runs).
    -- otherwise (test at bottom):
    --   W(b, b₀, G(ρ', c),
    --     L(ρ', c))
    | whil b c =>
        let b0 := Boolean.test r b
        let r' := Facts.kill r c
        match b0.const with
        | some false => []
        | _ => Command.loopCode b b0 (c.gen r')
                (c.lastIf r')

-- Last if of a body: L(ρ, c).
-- L(ρ, c) = some (P, e, X, Y)
-- when G(ρ, c) can be seen as
--   P, then if e then X else Y
-- and that if needs a jmp.
-- Code after the if, if short,
-- is copied into X and Y, so
-- the if is the last thing.
-- Otherwise none.
def Command.lastIf (r : List Boolean) : Command →
    Option (List MachineInstruction × Boolean ×
        List MachineInstruction × List MachineInstruction)
    -- an if with a jmp:
    --   ([], e', G(ρ₁, x),
    --    G(ρ₂, y))
    --   e' = T(ρ, e), ρ₁ ρ₂ as
    --   in G.
    | ifte e x y =>
        match (Boolean.test r e).const with
        | some _ => none
        | none =>
            if (x.gen (r ++ e.learn true)).length = 0 then none
            else if (y.gen (r ++ e.learn false)).length = 0 then none
            else some ([], Boolean.test r e, x.gen (r ++ e.learn true),
                y.gen (r ++ e.learn false))

    -- c₁ ; c₂, ρ₁ = post ρ c₁:
    -- L(ρ₁, c₂) = (P, ..):
    --   (G(ρ, c₁) ++ P, ..)
    -- L(ρ, c₁) = (P, e, X, Y)
    -- and |G(ρ₁, c₂)| ≤ 16:
    --   (P, e, X ++ G(ρ₁, c₂),
    --    Y ++ G(ρ₁, c₂))
    | seq c1 c2 =>
        match c2.lastIf (c1.post r) with
        | some (P, e, X, Y) =>
            some (c1.gen r ++ P, e, X, Y)
        | none =>
            let C2 := c2.gen (c1.post r)
            if C2.length ≤ 16 then
                match c1.lastIf r with
                | some (P, e, X, Y) =>
                    some (P, e, X ++ C2, Y ++ C2)
                | none => none
            else none

    | _ => none
end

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
-- 3 rounds of polish, and
-- G([], ·), no facts at the
-- start. Last, jumps that land
-- on a jmp go straight to its
-- target (Thread.pass, 8 times).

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
        ((Command.polish 3
          c.opt.lil.close.cprop.opt.close.band.split.opt.close.facts.tifs.opt.cprop.opt.close.tifs.opt.unroll.opt.tifs.opt.kprop.opt.split.opt.ra.sink.opt.split.opt.tifs.opt).gen [])
