import Imp.Source.Syntax
import Imp.Compiler.Facts

-- Closed forms for counting
-- loops, a source pass.
--
-- A loop whose body is only
-- assignments, ending with a
-- counter step:
--   while i < n do
--     (x := x + e ; y := f ;
--      i := i + 1)
-- with e, f, n not reading
-- anything the body writes,
-- runs N = n - i times, so it
-- becomes
--   if i < n then
--     (x := x + e * N ;
--      y := f ; i := n)
-- Also i ≤ n (N = n + 1 - i),
-- and m < i with i := i - 1
-- (N = i - m). x := x - e
-- gives x := x - e * N.

open Arithmetic Boolean Command

-- A list of assignments.
abbrev Asgs : Type := List (String × Arithmetic)

-- A body of assignments only,
-- in order.
def Command.asgs : Command → Option Asgs
    | skip => some []
    | assign x a => some [(x, a)]
    | seq c1 c2 =>
        match c1.asgs, c2.asgs with
        | some l1, some l2 => some (l1 ++ l2)
        | _, _ => none
    | _ => none

-- The list as a command.
def Asgs.cmd : Asgs → Command
    | [] => skip
    | [(x, a)] => assign x a
    | (x, a) :: L => seq (assign x a) (Asgs.cmd L)

-- Targets differ, and no value
-- reads an earlier target (W:
-- the targets so far).
def Asgs.ok : Asgs → List String → Bool
    | [], _ => true
    | (x, a) :: L, W =>
        a.vars.all (fun y => decide (y ∉ W)) &&
        decide (x ∉ L.map Prod.fst) &&
        Asgs.ok L (x :: W)

-- a = x + e (true) or
-- a = x - e (false)?
def Arithmetic.acc (x : String) : Arithmetic → Option (Bool × Arithmetic)
    | add a e =>
        if a = var x then some (true, e) else
        match a.acc x with
        | some (true, e1) => some (true, add e1 e)
        | _ => none
    | sub a e =>
        if a = var x then some (false, e) else
        match a.acc x with
        | some (false, e1) => some (false, add e1 e)
        | _ => none
    | _ => none

-- Loop b with counter step
-- i := st: the iteration count
-- N and the final value of i.
def Boolean.count (i : String) (st : Arithmetic) :
        Boolean → Option (Arithmetic × Arithmetic)
    | not (leq a b) =>
        if b = var i ∧ st = add (var i) (num 1)
        then some (sub a (var i), a)
        else if a = var i ∧ st = sub (var i) (num 1)
        then some (sub (var i) b, b)
        else none
    | leq a b =>
        if a = var i ∧ st = add (var i) (num 1)
        then some (sub (add b (num 1)) (var i),
            add b (num 1))
        else none
    | _ => none

-- Does a read nothing in T?
def Arithmetic.free (T : List String) (a : Arithmetic) : Bool :=
    a.vars.all (fun y => decide (y ∉ T))

-- The other assignments, after
-- N iterations.
def Asgs.close (T : List String) (N : Arithmetic) :
        Asgs → Option Asgs
    | [] => some []
    | (x, a) :: L =>
        match Asgs.close T N L with
        | none => none
        | some L' =>
            match a.acc x with
            | some (true, e) =>
                if e.free T
                then some ((x, add (var x) (mul e N)) :: L')
                else none
            | some (false, e) =>
                if e.free T
                then some ((x, sub (var x) (mul e N)) :: L')
                else none
            | none =>
                if a.free T
                then some ((x, a) :: L')
                else none

-- The closed form of while b c,
-- if there is one.
def Command.closeLoop (b : Boolean) (c : Command) : Option Command :=
    match c.asgs.map List.reverse with
    | some ((i, st) :: R) =>
        let Lo := R.reverse
        let T := i :: Lo.map Prod.fst
        match b.count i st with
        | some (N, f) =>
            match Asgs.close T N Lo with
            | some Lo' =>
                let Lr := Lo' ++ [(i, f)]
                if Asgs.ok (Lo ++ [(i, st)]) [] = true ∧
                    Asgs.ok Lr [] = true ∧ f.free T = true
                then some (ifte b (Asgs.cmd Lr) skip)
                else none
            | none => none
        | none => none
    | _ => none

-- The pass.
def Command.close : Command → Command
    | seq c1 c2 => seq c1.close c2.close
    | ifte b c1 c2 => ifte b c1.close c2.close
    | whil b c =>
        match closeLoop b c with
        | some R => R
        | none => whil b c.close
    | c => c
