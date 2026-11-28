import Imp.Source.Syntax
import Imp.Compiler.Facts

-- Loop splitting, a source
-- pass.
--
-- while B do (... if C then X
--             else Y ...)
-- where C, once false, stays
-- false whatever an iteration
-- with C false does (it reads
-- only counters that move one
-- way, or nothing the body
-- writes) becomes
--   while B ∧ C do (... X ...) ;
--   while B do (... Y ...)
-- The second loop no longer
-- tests C at all. Also the
-- mirror form: C, once true,
-- stays true. The second loop
-- also learns ¬C (facts).
--
-- A test the body never
-- changes leaves the loop:
--   if C then while B do (.X.)
--   else while B do (.Y.)
--
-- A test i < f ∧ i < g, with
-- f and g fixed by the body,
-- is settled up front: if
-- f ≤ g only i < f matters,
-- else only i < g. Such loops
-- may then close.

open Arithmetic Boolean Command

-- a is at least x: x, a sum
-- with such a part, or such a
-- part times k ≥ 1.
def Arithmetic.grows (x : String) : Arithmetic → Bool
    | var y => x == y
    | add a b => a.grows x || b.grows x
    | mul a (num k) => k != 0 && a.grows x
    | _ => false

-- a is at most x: x, or such a
-- part minus e.
def Arithmetic.shrinks (x : String) : Arithmetic → Bool
    | var y => x == y
    | sub a _ => a.shrinks x
    | _ => false

-- Every write of x in c is
-- x := x + a (x only grows).
def Command.up (x : String) : Command → Bool
    | skip => true
    | assign y a => x != y || a.grows x
    | seq c1 c2 => c1.up x && c2.up x
    | ifte _ c1 c2 => c1.up x && c2.up x
    | whil _ c => c.up x

-- Every write of x in c is
-- x := x - a (x only shrinks).
def Command.down (x : String) : Command → Bool
    | skip => true
    | assign y a => x != y || a.shrinks x
    | seq c1 c2 => c1.down x && c2.down x
    | ifte _ c1 c2 => c1.down x && c2.down x
    | whil _ c => c.down x

-- mono c v a: a run of c never
-- lowers a (v = true) or never
-- raises it (v = false).
def Arithmetic.mono (c : Command) : Bool → Arithmetic → Bool
    | _, num _ => true
    | v, var x => if v then c.up x else c.down x
    | v, add a b => a.mono c v && b.mono c v
    | v, mul a b => a.mono c v && b.mono c v
    | v, sub a b => a.mono c v && b.mono c (!v)

-- stays c v b: if b has the
-- value v before a run of c,
-- it has it after.
def Boolean.stays (c : Command) : Bool → Boolean → Bool
    | _, tru => true
    | _, fal => true
    | _, eq a b =>
        a.mono c true && a.mono c false &&
        b.mono c true && b.mono c false
    | v, leq a b => a.mono c (!v) && b.mono c v
    | v, not b => b.stays c (!v)
    | v, and a b => a.stays c v && b.stays c v

-- Ways to see c as "if C then
-- P else Q": (C, P, Q) means a
-- run of c from a store where
-- C is true is a run of P, and
-- from one where C is false a
-- run of Q.
def Command.cuts : Command → List (Boolean × Command × Command)
    | ifte b x y => [(b, x, y)]
    | seq c r =>
        (c.cuts.map fun t => (t.1, seq t.2.1 r, seq t.2.2 r)) ++
        (r.cuts.filter fun t =>
            t.1.vars.all fun y => !c.writes y).map
          fun t => (t.1, seq c t.2.1, seq c t.2.2)
    | _ => []

-- The first cut whose test
-- stays false on the Q side
-- (or true on the P side).
def Command.pick : List (Boolean × Command × Command) →
        Option (Boolean × Command × Command)
    | [] => none
    | (b, p, q) :: L =>
        if b.stays q false then some (b, p, q)
        else if b.stays p true then some (not b, q, p)
        else pick L

-- b means i < f: some (i, f).
def Boolean.bnd? : Boolean → Option (String × Arithmetic)
    | not (leq f (var i)) => some (i, f)
    | leq (var i) f => some (i, add f (num 1))
    | _ => none

-- Two bounds on one counter,
-- i < f and i < g, with f, g
-- not written by c: where
-- f ≤ g only i < f matters,
-- else only i < g. Gives
-- (f ≤ g, test if so, test if
-- not).
def Boolean.dom (c : Command) : Boolean →
        Option (Boolean × Boolean × Boolean)
    | and x b =>
        match b.bnd? with
        | some (j, g) =>
            let ok := fun (f : Arithmetic) =>
                (f.vars ++ g.vars).all fun y => !c.writes y
            match x.bnd? with
            | some (i, f) =>
                if i = j ∧ ok f = true
                then some (leq f g, x, b) else none
            | none =>
                match x with
                | and x1 a =>
                    match a.bnd? with
                    | some (i, f) =>
                        if i = j ∧ ok f = true
                        then some (leq f g, x, and x1 b)
                        else none
                    | none => none
                | _ => none
        | none => none
    | _ => none

-- while b do c, with b's bounds
-- settled up front:
--   if f ≤ g then while b₁ do c
--   else while b₂ do c
def Command.bound : Nat → Boolean → Command → Command
    | 0, b, c => whil b c
    | n + 1, b, c =>
        match b.dom c with
        | some (g, b1, b2) =>
            ifte g (bound n b1 c) (bound n b2 c)
        | none => whil b c

-- Split while B do c, at most
-- n times.
def Command.splitLoop : Nat → Boolean → Command → Command
    | 0, b, c => bound 2 b c
    | n + 1, b, c =>
        match pick c.cuts with
        | some (t, p, q) =>
            if t.vars.all fun y => !c.writes y then
                ifte t (splitLoop n b p) (splitLoop n b q)
            else
            seq (splitLoop n (and b t) p)
                (splitLoop n b (q.fx (t.learn false)))
        | none => bound 2 b c

-- The pass, bottom-up.
def Command.split : Command → Command
    | seq c1 c2 => seq c1.split c2.split
    | ifte b c1 c2 => ifte b c1.split c2.split
    | whil b c => splitLoop 4 b c.split
    | c => c
