import Imp.Source.Syntax
import Imp.Compiler.Fold

-- Source-level simplification,
-- run before code generation:
-- constant conditions, double
-- not, and with constants,
-- x := x, skips, and writes
-- overwritten right away.

-- Does a read variable x?
def Arithmetic.reads (x : String) : Arithmetic → Bool
    | num _ => false
    | var y => x == y
    | add a b => a.reads x || b.reads x
    | sub a b => a.reads x || b.reads x
    | mul a b => a.reads x || b.reads x

-- ¬b, folded.
def Boolean.mkNot : Boolean → Boolean
    | tru => fal
    | fal => tru
    | not b => b
    | b => not b

-- a ∧ b, folded.
def Boolean.mkAnd : Boolean → Boolean → Boolean
    | tru, b => b
    | fal, _ => fal
    | a, tru => a
    | _, fal => fal
    | a, b => and a b

-- a = b, folded.
def Boolean.mkEq (a b : Arithmetic) : Boolean :=
    match a, b with
    | .num n, .num m => if n = m then tru else fal
    | a, b => if a = b then tru else eq a b

-- a ≤ b, folded.
def Boolean.mkLeq (a b : Arithmetic) : Boolean :=
    match a, b with
    | .num n, .num m => if n ≤ m then tru else fal
    | .num 0, _ => tru
    | a, b => if a = b then tru else leq a b

-- Simplify a condition;
-- operands are folded first.
def Boolean.simp : Boolean → Boolean
    | tru => tru
    | fal => fal
    | eq a b => mkEq a.fold b.fold
    | leq a b => mkLeq a.fold b.fold
    | not b => mkNot b.simp
    | and a b => mkAnd a.simp b.simp

-- x := a, with x := x dropped.
def Command.mkAssign (x : String) (a : Arithmetic) : Command :=
    if a = .var x then skip else assign x a

-- c₁ ; c₂ without skips, and
-- x := a ; x := b becomes
-- x := b when b doesn't read x.
def Command.mkSeq : Command → Command → Command
    | skip, c => c
    | c, skip => c
    | assign x a, assign y b =>
        if x = y ∧ b.reads x = false
        then assign y b
        else seq (assign x a) (assign y b)
    | assign x a, seq (assign y b) r =>
        if x = y ∧ b.reads x = false
        then seq (assign y b) r
        else seq (assign x a) (seq (assign y b) r)
    | c1, c2 => seq c1 c2

-- if with a constant condition.
def Command.mkIf (b : Boolean) (c1 c2 : Command) : Command :=
    match b with
    | .tru => c1
    | .fal => c2
    | b => ifte b c1 c2

-- while false is skip.
def Command.mkWhile (b : Boolean) (c : Command) : Command :=
    match b with
    | .fal => skip
    | b => whil b c

-- Simplify a command,
-- bottom-up. Assigned values
-- are folded first.
def Command.opt : Command → Command
    | skip => skip
    | assign x a => mkAssign x a.fold
    | seq c1 c2 => mkSeq c1.opt c2.opt
    | ifte b c1 c2 => mkIf b.simp c1.opt c2.opt
    | whil b c => mkWhile b.simp c.opt
