import Imp.Source.Syntax
import Imp.Compiler.Simp

-- Constant propagation with
-- loop peeling, a source pass.
--
-- An env E maps some variables
-- to the value they are known
-- to hold. Reads of them become
-- numbers, which then fold.
--
-- A loop whose body gets
-- simpler with E (counters set
-- just before it, ...) has its
-- first iteration peeled:
--   while b do c
--   =>
--   if b then (c ; while b do c)
-- The peeled copy uses E; the
-- loop itself only uses what
-- its body never writes.

deriving instance DecidableEq for Boolean
deriving instance DecidableEq for Command

-- Known values.
abbrev Env : Type := String → Option Nat

-- E with x known to be v (or
-- unknown, if v is none).
def Env.set (E : Env) (x : String) (v : Option Nat) : Env :=
    fun y => if y = x then v else E y

-- What E1 and E2 agree on.
def Env.merge (E1 E2 : Env) : Env :=
    fun y => if E1 y = E2 y then E1 y else none

-- Does c write x?
def Command.writes (x : String) : Command → Bool
    | skip => false
    | assign y _ => x == y
    | seq c1 c2 => c1.writes x || c2.writes x
    | ifte _ c1 c2 => c1.writes x || c2.writes x
    | whil _ c => c.writes x

-- E without what c writes.
def Env.kill (E : Env) (c : Command) : Env :=
    fun y => if c.writes y then none else E y

-- The value of a, if a number.
def Arithmetic.val? : Arithmetic → Option Nat
    | num n => some n
    | _ => none

-- Known variables to numbers.
def Arithmetic.subst (E : Env) : Arithmetic → Arithmetic
    | num n => num n
    | var x =>
        match E x with
        | some n => num n
        | none => var x
    | add a b => add (a.subst E) (b.subst E)
    | sub a b => sub (a.subst E) (b.subst E)
    | mul a b => mul (a.subst E) (b.subst E)

def Boolean.subst (E : Env) : Boolean → Boolean
    | tru => tru
    | fal => fal
    | eq a b => eq (a.subst E) (b.subst E)
    | leq a b => leq (a.subst E) (b.subst E)
    | not b => not (b.subst E)
    | and a b => and (a.subst E) (b.subst E)

-- Propagate E through c. Gives
-- the new command and the env
-- that holds after it.
def Command.peel : Env → Command → Command × Env
    | E, skip => (skip, E)
    | E, assign x a =>
        let a' := (a.subst E).fold
        (assign x a', E.set x a'.val?)
    | E, seq c1 c2 =>
        let r1 := peel E c1
        let r2 := peel r1.2 c2
        (seq r1.1 r2.1, r2.2)
    | E, ifte b c1 c2 =>
        match (b.subst E).simp with
        | .tru => peel E c1
        | .fal => peel E c2
        | b' =>
            let r1 := peel E c1
            let r2 := peel E c2
            (ifte b' r1.1 r2.1, r1.2.merge r2.2)
    | E, whil b c =>
        -- K: true on every pass.
        let K := E.kill c
        let cK := (peel K c).1
        let cE := (peel E c).1
        let loop := whil (b.subst K).simp cK
        if cE = cK then (loop, K)
        else (ifte (b.subst E).simp (seq cE loop) skip, K)

-- Start knowing nothing.
def Command.cprop (c : Command) : Command :=
    (c.peel fun _ => none).1
