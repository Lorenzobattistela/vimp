import Imp.Source.Syntax
import Imp.Compiler.Peel

-- Constant propagation into
-- tests.
-- An env ρ maps some variables
-- to the value they are known
-- to have at a point of the
-- program. Tests of if and the
-- entry test of while are
-- rewritten with ρ and folded,
-- so a known variable costs
-- nothing in them.

-- ρ x = some n: x holds n.
-- (Env is from Peel.lean.)

-- Nothing known.
def Env.empty : Env := fun _ => none

-- ρ[x ↦ n]
def Env.put (e : Env) (x : String) (n : Nat) : Env :=
    fun y => if y = x then some n else e y

-- ρ without x.
def Env.unset (e : Env) (x : String) : Env :=
    fun y => if y = x then none else e y

-- What both ρ₁ and ρ₂ know.
def Env.meet (e1 e2 : Env) : Env :=
    fun y =>
        match e1 y with
        | some n => if e2 y = some n then some n else none
        | none => none

-- A(c, x): c may write x.
def Command.assigns : Command → String → Bool
    | .skip, _ => false
    | .assign y _, x => y == x
    | .seq c1 c2, x => c1.assigns x || c2.assigns x
    | .ifte _ c1 c2, x => c1.assigns x || c2.assigns x
    | .whil _ c, x => c.assigns x

-- ρ without what c may write.
def Env.drop (e : Env) (c : Command) : Env :=
    fun y => if c.assigns y then none else e y

-- Folding with ρ: Pa(ρ, a).
-- Known variables become
-- numbers; an operator on two
-- numbers becomes a number.
def Arithmetic.pe (e : Env) : Arithmetic → Arithmetic
    | .num n => .num n
    | .var x =>
        match e x with
        | some n => .num n
        | none => .var x
    | .add a b =>
        match a.pe e, b.pe e with
        | .num x, .num y => .num (x + y)
        | a', b' => .add a' b'
    | .sub a b =>
        match a.pe e, b.pe e with
        | .num x, .num y => .num (x - y)
        | a', b' => .sub a' b'
    | .mul a b =>
        match a.pe e, b.pe e with
        | .num x, .num y => .num (x * y)
        | a', b' => .mul a' b'

-- Folding a test: Pb(ρ, b).
-- Comparisons of two numbers
-- become true or false; not
-- and and of true / false are
-- simplified.
def Boolean.pe (e : Env) : Boolean → Boolean
    | .tru => .tru
    | .fal => .fal
    | .eq a b =>
        match a.pe e, b.pe e with
        | .num x, .num y =>
            if x = y then .tru else .fal
        | a', b' => .eq a' b'
    | .leq a b =>
        match a.pe e, b.pe e with
        | .num x, .num y =>
            if x ≤ y then .tru else .fal
        | a', b' => .leq a' b'
    | .not a =>
        match a.pe e with
        | .tru => .fal
        | .fal => .tru
        | a' => .not a'
    | .and a b =>
        match a.pe e, b.pe e with
        | .fal, _ => .fal
        | _, .fal => .fal
        | .tru, b' => b'
        | a', .tru => a'
        | a', b' => .and a' b'

-- ρ after c: Post(ρ, c).
--   x := a: x ↦ n if Pa(ρ, a)
--   is the number n, else x
--   unknown.
--   if: what both branches
--   know (x not written: as
--   before, so a lookup does
--   not go down both sides).
--   while: ρ without what the
--   body may write.
def Command.after (e : Env) : Command → Env
    | .skip => e
    | .assign x a =>
        match a.pe e with
        | .num n => e.put x n
        | _ => e.unset x
    | .seq c1 c2 => c2.after (c1.after e)
    | .ifte b c1 c2 =>
        let e1 := c1.after e
        let e2 := c2.after e
        fun y =>
            if (Command.ifte b c1 c2).assigns y
            then Env.meet e1 e2 y
            else e y
    | .whil b c => e.drop (.whil b c)
