import Imp.Source.Syntax
import Imp.Compiler.Split

-- Range guards for equality
-- tests in loops, a source
-- pass run before splitting.
--
-- A test t on x = k (or not,
-- and, of such tests) has a
-- fixed value v when x is
-- outside some range [lo, hi].
-- In a loop body where x only
-- grows (or only shrinks),
--   if t then P else Q
-- becomes, with W = P if v,
-- else Q:
--   if lo ≤ x then
--     (if x ≤ hi then
--        (if t then P else Q)
--      else W)
--   else W
-- lo ≤ x and x ≤ hi settle as
-- x moves, so Command.split
-- can take them out of the
-- loop: the loop for x < lo
-- and the one for x > hi run
-- W with no test at all.

open Arithmetic Boolean Command

-- Some (x, lo, hi, v): when x
-- is below lo or above hi, b
-- has the value v.
def Boolean.span : Boolean → Option (String × Nat × Nat × Bool)
    | eq (var x) (num k) => some (x, k, k, false)
    | eq (num k) (var x) => some (x, k, k, false)
    | not b =>
        match b.span with
        | some (x, l, h, v) => some (x, l, h, !v)
        | none => none
    | and a b =>
        match a.span, b.span with
        | some (x, l, h, false), _ => some (x, l, h, false)
        | _, some (x, l, h, false) => some (x, l, h, false)
        | some (x, l, h, true), some (y, l', h', true) =>
            if x = y
            then some (x, min l l', max h h', true)
            else none
        | _, _ => none
    | _ => none

-- if t then p else q, with
-- the guards on x ∈ [lo, hi]
-- and w outside.
def Command.guardRange (x : String) (lo hi : Nat)
        (t : Boolean) (p q w : Command) : Command :=
    if lo = 0
    then ifte (leq (var x) (num hi)) (ifte t p q) w
    else ifte (leq (num lo) (var x))
        (ifte (leq (var x) (num hi)) (ifte t p q) w) w

-- if t then p else q, guarded
-- when x moves one way in the
-- loop body c.
def Command.bandIf (c : Command) (t : Boolean)
        (p q : Command) : Command :=
    match t.span with
    | some (x, lo, hi, v) =>
        if c.up x || c.down x
        then guardRange x lo hi t p q (if v then p else q)
        else ifte t p q
    | none => ifte t p q

-- The ifs at the top of a
-- loop body c (not inside
-- branches or inner loops).
def Command.bandIn (c : Command) : Command → Command
    | seq a b => seq (bandIn c a) (bandIn c b)
    | ifte t p q => bandIf c t p q
    | d => d

-- The pass, bottom-up.
def Command.band : Command → Command
    | seq c1 c2 => seq c1.band c2.band
    | ifte b c1 c2 => ifte b c1.band c2.band
    | whil b c =>
        let c' := c.band
        whil b (c'.bandIn c')
    | c => c
