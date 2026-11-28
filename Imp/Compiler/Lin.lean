import Imp.Source.Syntax
import Imp.Compiler.Fold
import Imp.Compiler.Facts

-- Sums of products, a rewrite
-- of arithmetic.
--
-- a is read as k₁·t₁ + ... +
-- kₙ·tₙ + c, where the tᵢ are
-- variables, products of them,
-- or differences (kept whole).
-- Equal terms are merged, and
-- products are spread over
-- sums: s + i * (j + 1) + i * j
-- becomes s + (i * j) * 2 + i.

open Arithmetic

-- Terms with their counts.
abbrev Terms : Type := List (Arithmetic × Nat)

-- Add k · t.
def Terms.add1 (t : Arithmetic) (k : Nat) : Terms → Terms
    | [] => [(t, k)]
    | (u, j) :: L =>
        if u = t then (u, j + k) :: L
        else (u, j) :: Terms.add1 t k L

def Terms.plus : Terms → Terms → Terms
    | [], B => B
    | (t, k) :: A, B => Terms.add1 t k (Terms.plus A B)

def Terms.scale (c : Nat) (A : Terms) : Terms :=
    if c = 0 then [] else A.map fun p => (p.1, c * p.2)

-- k · t times B.
def Terms.mul1 (t : Arithmetic) (k : Nat) : Terms → Terms
    | [] => []
    | (u, j) :: B => (mul t u, k * j) :: Terms.mul1 t k B

def Terms.times : Terms → Terms → Terms
    | [], _ => []
    | (t, k) :: A, B => Terms.plus (Terms.mul1 t k B) (Terms.times A B)

-- a as terms and a constant.
def Arithmetic.lin : Arithmetic → Terms × Nat
    | num n => ([], n)
    | var x => ([(var x, 1)], 0)
    | add a b =>
        match a.lin, b.lin with
        | (A, c), (B, d) => (Terms.plus A B, c + d)
    | mul a b =>
        match a.lin, b.lin with
        | (A, c), (B, d) =>
            (Terms.plus (Terms.times A B)
                (Terms.plus (Terms.scale d A) (Terms.scale c B)),
             c * d)
    | sub a b => ([(sub a b, 1)], 0)

-- Back to an expression.
def Terms.emit : Terms → Nat → Arithmetic
    | [], c => num c
    | (t, k) :: L, c => mkAdd (mkMul t (num k)) (Terms.emit L c)

-- t as x * q: q.
def Arithmetic.quo (x : String) : Arithmetic → Option Arithmetic
    | var y => if y = x then some (num 1) else none
    | mul (var y) u => if y = x then some u else none
    | mul u (var y) => if y = x then some u else none
    | _ => none

-- Terms that are x * q (as q),
-- and the others.
def Terms.part (x : String) : Terms → Terms × Terms
    | [] => ([], [])
    | (t, k) :: L =>
        match t.quo x, Terms.part x L with
        | some q, (P, R) => ((q, k) :: P, R)
        | none, (P, R) => (P, (t, k) :: R)

-- x * (P) + (R + c): the terms
-- with x as a factor share it.
def Terms.factor (A : Terms) (c : Nat) (x : String) : Arithmetic :=
    match Terms.part x A with
    | (P, R) =>
        (mkAdd (mkMul (var x) (Terms.emit P 0)) (Terms.emit R c)).fold

-- Variables that are a factor
-- of some term.
def Terms.facs : Terms → List String
    | [] => []
    | (var y, _) :: L => y :: Terms.facs L
    | (mul (var y) (var z), _) :: L => y :: z :: Terms.facs L
    | (mul (var y) _, _) :: L => y :: Terms.facs L
    | (mul _ (var y), _) :: L => y :: Terms.facs L
    | _ :: L => Terms.facs L

-- The smallest of e and the
-- forms factored by each of xs.
def Terms.pick (A : Terms) (c : Nat) : List String → Arithmetic → Arithmetic
    | [], e => e
    | x :: xs, e =>
        let g := Terms.factor A c x
        Terms.pick A c xs (if g.sz < e.sz then g else e)

-- The smallest of the folded
-- form, the sum form, and the
-- sum form with a common
-- factor taken out:
-- s + i*j*16 + i*120 becomes
-- s + i * (j*16 + 120).
def Arithmetic.norm (a : Arithmetic) : Arithmetic :=
    let f := a.fold
    match f.lin with
    | (A, c) =>
        let e := Terms.pick A c (Terms.facs A) (Terms.emit A c).fold
        if e.sz < f.sz then e else f
