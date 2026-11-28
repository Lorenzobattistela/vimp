import Imp.Source.Syntax
import Imp.Compiler.Peel

-- Constant propagation with
-- light peeling, a source pass.
-- Like Command.peel, but only a
-- loop with at most one level
-- of loops inside is peeled
-- (when its test gets simpler
-- with what is known), and the
-- peeled copy is not compared
-- with the loop. So it stays
-- cheap on big unrolled code.
-- A loop whose test is false
-- on entry is dropped. A loop
-- whose test is false after
-- the peeled copy runs at most
-- once: only that copy stays,
--   if b then c'
-- With o = true (kprop1) only
-- such loops are peeled, so
-- the code does not grow.
--
-- Known values are a list of
-- (x, n) pairs, each one true
-- in the store. A list stays
-- fast to read after many
-- merges (an Env would not).

abbrev Known : Type := List (String × Nat)

-- Read: the first pair for y.
def Known.get (L : Known) : Env :=
    fun y => L.lookup y

-- L with x set to v (or
-- unknown, if v is none).
def Known.set (L : Known) (x : String) : Option Nat → Known
    | some n => (x, n) :: L.filter (fun p => p.1 != x)
    | none => L.filter (fun p => p.1 != x)

-- Pairs in both lists.
def Known.merge (L1 L2 : Known) : Known :=
    L1.filter (fun p => decide (p ∈ L2))

-- L without what c writes.
def Known.kill (L : Known) (c : Command) : Known :=
    L.filter (fun p => !c.writes p.1)

-- No loop inside?
def Command.flat : Command → Bool
    | seq c1 c2 => c1.flat && c2.flat
    | ifte _ c1 c2 => c1.flat && c2.flat
    | whil _ _ => false
    | _ => true

-- At most one level of loops
-- inside?
def Command.flat1 : Command → Bool
    | seq c1 c2 => c1.flat1 && c2.flat1
    | ifte _ c1 c2 => c1.flat1 && c2.flat1
    | whil _ c => c.flat
    | _ => true

def Command.prop (o : Bool) : Known → Command → Command × Known
    | L, skip => (skip, L)
    | L, assign x a =>
        let a' := (a.subst L.get).fold
        (assign x a', L.set x a'.val?)
    | L, seq c1 c2 =>
        let r1 := prop o L c1
        let r2 := prop o r1.2 c2
        (seq r1.1 r2.1, r2.2)
    | L, ifte b c1 c2 =>
        match (b.subst L.get).simp with
        | .tru => prop o L c1
        | .fal => prop o L c2
        | b' =>
            let r1 := prop o L c1
            let r2 := prop o L c2
            (ifte b' r1.1 r2.1, r1.2.merge r2.2)
    | L, whil b c =>
        match (b.subst L.get).simp with
        | .fal => (skip, L)
        | bE =>
            let K := L.kill c
            let bK := (b.subst K.get).simp
            let loop := whil bK (prop o K c).1
            if c.flat1 ∧ bE ≠ bK then
                let r := prop o L c
                match (b.subst r.2.get).simp with
                | .fal => (ifte bE r.1 skip, K)
                | _ =>
                    if o then (loop, K)
                    else (ifte bE (seq r.1 loop) skip, K)
            else (loop, K)

-- Start knowing nothing.
def Command.kprop (c : Command) : Command :=
    (c.prop false []).1

-- Only loops that run at most
-- once are peeled.
def Command.kprop1 (c : Command) : Command :=
    (c.prop true []).1
