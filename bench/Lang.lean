import Imp.Source.Syntax

-- Small helpers for writing IMP
-- programs in the benchmarks.
-- They only build ordinary IMP
-- syntax: the compiler sees the
-- same trees as if they were
-- written by hand.

namespace Bench

-- Numbers and arithmetic:
--   v "x"      variable x
--   3          number 3
--   a + b etc. add / sub / mul
def v (x : String) : Arithmetic :=
    .var x

instance : OfNat Arithmetic n where
    ofNat := .num n

instance : Add Arithmetic where
    add := .add

instance : Sub Arithmetic where
    sub := .sub

instance : Mul Arithmetic where
    mul := .mul

-- Comparisons. IMP only has = and
-- ≤, so the others are built from
-- them with not.
def eq (a b : Arithmetic) : Boolean :=
    .eq a b

def le (a b : Arithmetic) : Boolean :=
    .leq a b

-- a < b is ¬(b ≤ a)
def lt (a b : Arithmetic) : Boolean :=
    .not (.leq b a)

-- a ≠ b is ¬(a = b)
def ne (a b : Arithmetic) : Boolean :=
    .not (.eq a b)

-- a ∨ b is ¬(¬a ∧ ¬b)
def orb (a b : Boolean) : Boolean :=
    .not (.and (.not a) (.not b))

-- Commands.
def asg (x : String) (a : Arithmetic) : Command :=
    .assign x a

def ifElse (b : Boolean) (c₁ c₂ : Command) : Command :=
    .ifte b c₁ c₂

-- if without else
def ifThen (b : Boolean) (c : Command) : Command :=
    .ifte b c .skip

def loop (b : Boolean) (c : Command) : Command :=
    .whil b c

-- c₁ ; c₂ ; ... ; cₙ
def block : List Command → Command
    | []      => .skip
    | [c]     => c
    | c :: cs => .seq c (block cs)

end Bench
