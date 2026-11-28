import Imp.Source.Syntax

-- Arithmetic folding: a source
-- pass that folds constants and
-- removes identities. It keeps
-- Arithmetic.eval unchanged
-- (see Imp/Proofs/Fold.lean).

deriving instance DecidableEq for Arithmetic

open Arithmetic

-- a + b, simplified:
--   m + n   => (m+n)
--   0 + b   => b
--   a + 0   => a
--   (x+m)+n => x + (m+n)
--   m+(x+n) => x + (m+n)
def Arithmetic.mkAdd : Arithmetic → Arithmetic → Arithmetic
    | num m, num n => num (m + n)
    | num 0, b => b
    | a, num 0 => a
    | add x (num m), num n => add x (num (m + n))
    | num m, add x (num n) => add x (num (m + n))
    | a, b => add a b

-- a - b, simplified (Nat sub
-- is truncated):
--   m - n     => (m-n)
--   a - 0     => a
--   0 - b     => 0
--   (x-m)-n   => x - (m+n)
--   (x+m)-n   => x + (m-n) if
--     n ≤ m, else x - (n-m)
--   (x+y) - y => x
--   (x+y) - x => y
--   a - a     => 0
def Arithmetic.mkSub : Arithmetic → Arithmetic → Arithmetic
    | num m, num n => num (m - n)
    | a, num 0 => a
    | num 0, _ => num 0
    | sub x (num m), num n => sub x (num (m + n))
    | add x (num m), num n =>
        if n ≤ m then mkAdd x (num (m - n))
        else sub x (num (n - m))
    | add x y, b =>
        if y = b then x
        else if x = b then y
        else sub (add x y) b
    | a, b =>
        if a = b then num 0
        else sub a b

-- a * b, simplified:
--   m * n => (m*n)
--   0 * b => 0,  a * 0 => 0
--   1 * b => b,  a * 1 => a
--   (x*m)*n => x * (m*n)
--   m*(n*x) => (m*n) * x
def Arithmetic.mkMul : Arithmetic → Arithmetic → Arithmetic
    | num m, num n => num (m * n)
    | num 0, _ => num 0
    | _, num 0 => num 0
    | num 1, b => b
    | a, num 1 => a
    | mul x (num m), num n => mul x (num (m * n))
    | num m, mul (num n) x => mul (num (m * n)) x
    | a, b => mul a b

-- Fold bottom-up.
def Arithmetic.fold : Arithmetic → Arithmetic
    | num n => num n
    | var x => var x
    | add a b => mkAdd a.fold b.fold
    | sub a b => mkSub a.fold b.fold
    | mul a b => mkMul a.fold b.fold
