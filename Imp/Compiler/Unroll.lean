import Imp.Source.Syntax
import Imp.Compiler.Split
import Imp.Compiler.Close
import Imp.Compiler.Lin
import Imp.Compiler.Sched

-- Loop unrolling, a source
-- pass.
--
-- A loop whose body c is only
-- assignments, and whose test
-- b, once false, stays false
-- (see Boolean.stays):
--   while b do c
-- becomes
--   while b₂ do c₂ ;
--   if b then c
-- c₂ is two runs of c as one
-- list of assignments (each
-- value in terms of the store
-- before), so x := x - d twice
-- is x := x - d * 2 (values in
-- sum form, Arithmetic.norm:
-- s := s + i ; i := i + 1
-- twice is s := s + i * 2 + 1 ;
-- i := i + 2). b₂ is b
-- after one run of c: b₂ true
-- means b holds now and after
-- one run. When b₂ fails, at
-- most one run is left.
--
-- Done again on the new loop,
-- this gives 4, 8, ... runs per
-- pass, while the body stays
-- small.

open Arithmetic Boolean Command

-- A substitution: a value for
-- every variable.
abbrev Subst : Type := String → Arithmetic

def Arithmetic.sbs (M : Subst) : Arithmetic → Arithmetic
    | num n => num n
    | var x => M x
    | add a b => add (a.sbs M) (b.sbs M)
    | sub a b => sub (a.sbs M) (b.sbs M)
    | mul a b => mul (a.sbs M) (b.sbs M)

def Boolean.sbs (M : Subst) : Boolean → Boolean
    | tru => tru
    | fal => fal
    | eq a b => eq (a.sbs M) (b.sbs M)
    | leq a b => leq (a.sbs M) (b.sbs M)
    | not b => not (b.sbs M)
    | and a b => and (a.sbs M) (b.sbs M)

-- Comparisons in sum form.
def Boolean.norm : Boolean → Boolean
    | eq a b => eq a.norm b.norm
    | leq a b => leq a.norm b.norm
    | not b => not b.norm
    | and a b => and a.norm b.norm
    | b => b

-- Bindings, latest first.
abbrev Binds : Type := List (String × Arithmetic)

def Binds.get (E : Binds) (y : String) : Arithmetic :=
    match E.lookup y with
    | some a => a
    | none => var y

-- Values after running L, as
-- expressions over the store
-- before E's bindings.
def Asgs.subL (E : Binds) : Asgs → Binds
    | [] => E
    | (x, a) :: L => Asgs.subL ((x, (a.sbs E.get).norm) :: E) L

-- Values after running L.
def Asgs.vals (L : Asgs) : Subst := (Asgs.subL [] L).get

-- An order for the targets T
-- with values M: each value
-- reads no target set before
-- it.
def Subst.order (M : Subst) : Nat → List String → Option Asgs
    | _, [] => some []
    | 0, _ => none
    | n + 1, T =>
        match T.find? (fun x =>
            T.all fun y => y == x || !(M y).reads x) with
        | some x =>
            match Subst.order M n (T.erase x) with
            | some L => some ((x, M x) :: L)
            | none => none
        | none => none

-- Two runs of the body L as
-- one list, if it can be put
-- in order.
def Asgs.twice1 (L : Asgs) : Option Asgs :=
    let M := Asgs.vals (L ++ L)
    let T := (L.map Prod.fst).eraseDups
    match Subst.order M T.length T with
    | some L2 =>
        if Asgs.ok L2 [] = true ∧
            (L.map Prod.fst).all (· ∈ L2.map Prod.fst) = true
        then some L2 else none
    | none => none

-- L2 ends with the same values
-- as L1, term by term.
def Asgs.check (L1 L2 : Asgs) : Bool :=
    (L1.map Prod.fst ++ L2.map Prod.fst).all fun y =>
        (Asgs.vals L2 y).same (Asgs.vals L1 y)

-- L rescheduled (Sched.plan),
-- if the check passes.
def Asgs.sched (L : Asgs) : Option Asgs :=
    let T := (L.map Prod.fst).eraseDups
    match Sched.plan (Asgs.vals L) T.length [] T with
    | some L2 =>
        if Asgs.check L L2 = true then some L2 else none
    | none => none

-- In order if possible, else
-- rescheduled.
def Asgs.twice (L : Asgs) : Option Asgs :=
    match Asgs.twice1 L with
    | some L2 => some L2
    | none => Asgs.sched (L ++ L)

-- c twice; L is c's list.
def Command.twice (c : Command) (L : Asgs) : Command :=
    match Asgs.twice L with
    | some L2 => Asgs.cmd L2
    | none => seq c c

-- One unrolling of while b do c:
-- the new test and body.
def Command.unroll1 (b : Boolean) (c : Command) :
        Option (Boolean × Command) :=
    match c.asgs with
    | some L =>
        if c.sz + b.sz ≤ 60 then
            let b2 := (b.sbs (Asgs.vals L)).norm.simp
            let c2 := c.twice L
            if b.stays c false = true ∧ c2.sz + b2.sz ≤ 60
            then some (b2, c2) else none
        else none
    | none => none

-- if b then c, unless c is a
-- loop on its own.
def Command.guard (b : Boolean) (c : Command) : Command :=
    match c with
    | whil _ _ => c
    | _ => ifte b c skip

-- Unroll up to n times. With g,
-- each step goes under its own
-- test, smallest first:
--   if b₂ then (if b₄ then
--     (... ; if b₄ then c₄) ;
--     if b₂ then c₂) ;
--   if b then c
-- A search that doubles: with
-- k runs left, about 2 log k
-- tests, not one per step. A
-- short loop stops after the
-- first test or two.
def Command.unrollLoop (g : Bool) : Nat → Boolean → Command → Command
    | 0, b, c => whil b c
    | n + 1, b, c =>
        match unroll1 b c with
        | some (b2, c2) =>
            let r := unrollLoop g n b2 c2
            let r := if g then guard b2 r else r
            seq r (ifte b c skip)
        | none => whil b c

-- The pass, bottom-up; l loops
-- around. The deeper a loop,
-- the fewer times it tends to
-- run: 32 runs per pass at the
-- top, 16 inside one loop, 8
-- inside two.
def Command.unrollAt (l : Nat) : Command → Command
    | seq c1 c2 => seq (unrollAt l c1) (unrollAt l c2)
    | ifte b c1 c2 => ifte b (unrollAt l c1) (unrollAt l c2)
    | whil b c =>
        if l < 1 then unrollLoop true 5 b (unrollAt (l + 1) c)
        else if l < 2 then unrollLoop true 4 b (unrollAt (l + 1) c)
        else unrollLoop false 3 b (unrollAt (l + 1) c)
    | c => c

def Command.unroll (c : Command) : Command :=
    c.unrollAt 0
