import Imp.Source.Syntax
import Imp.Compiler.Close
import Imp.Compiler.Lin

-- Rescheduling a list of
-- assignments, checked.
--
-- Given a list L1 (run in
-- order), find a shorter list
-- L2 with the same effect. Each
-- target gets one write. Its
-- value is either its final
-- value over the old store, or
-- y + R, where y was already
-- written and its final value
-- is part of the target's:
--   t := a + b ; a := b ;
--   b := t (twice)
-- becomes
--   a := a + b ; t := a + b ;
--   b := t
-- The search is a guess; the
-- result is kept only if each
-- variable ends with the same
-- sum of terms as with L1
-- (Asgs.check).

open Arithmetic

-- Final values after L.
abbrev Vals : Type := String → Arithmetic

-- A without k copies of t.
def Terms.take (k : Nat) (t : Arithmetic) : Terms → Option Terms
    | [] => none
    | (u, j) :: L =>
        if u = t then
            if k = j then some L
            else if k < j then some ((u, j - k) :: L)
            else none
        else
            match Terms.take k t L with
            | some L' => some ((u, j) :: L')
            | none => none

-- A - B, if B is part of A.
def Terms.minus : Terms → Terms → Option Terms
    | A, [] => some A
    | A, (t, k) :: B =>
        match Terms.take k t A with
        | some A' => Terms.minus A' B
        | none => none

-- a - b, if b is part of a.
def Arithmetic.diff (a b : Arithmetic) : Option Arithmetic :=
    match a.lin, b.lin with
    | (A, c), (B, d) =>
        if d ≤ c then
            match Terms.minus A B with
            | some R => some (Terms.emit R (c - d)).norm
            | none => none
        else none

-- First y in Y with M x = y + R
-- and R free of W.
def Sched.via (M : Vals) (W : List String) (v : Arithmetic) :
        List String → Option Arithmetic
    | [] => none
    | y :: Y =>
        match v.diff (M y) with
        | some R =>
            if R.free W then some (mkAdd (var y) R)
            else Sched.via M W v Y
        | none => Sched.via M W v Y

-- A value for x, once the
-- targets W are written.
def Sched.expr (M : Vals) (W : List String) (x : String) :
        Option Arithmetic :=
    if (M x).free W then some (M x)
    else Sched.via M W (M x) W

-- The cheapest of the targets
-- in R that can be written now
-- and leaves the others
-- writable.
def Sched.best (M : Vals) (W R : List String) :
        List String → Option (String × Arithmetic)
        → Option (String × Arithmetic)
    | [], b => b
    | x :: X, b =>
        match Sched.expr M W x with
        | some e =>
            let ok := R.all fun z =>
                z == x || (Sched.expr M (x :: W) z).isSome
            let b' :=
                match b with
                | some (y, f) =>
                    if ok ∧ e.sz < f.sz then some (x, e)
                    else some (y, f)
                | none => if ok then some (x, e) else none
            Sched.best M W R X b'
        | none => Sched.best M W R X b

-- Write the targets R, given W
-- done.
def Sched.plan (M : Vals) : Nat → List String → List String
        → Option Asgs
    | _, _, [] => some []
    | 0, _, _ => none
    | n + 1, W, R =>
        match Sched.best M W R R none with
        | some (x, e) =>
            match Sched.plan M n (x :: W) (R.erase x) with
            | some L => some ((x, e) :: L)
            | none => none
        | none => none

-- Same sum of terms?
def Terms.same : Terms → Terms → Bool
    | [], B => B.isEmpty
    | p :: A, B => decide (p ∈ B) && Terms.same A (B.erase p)

def Arithmetic.same (a b : Arithmetic) : Bool :=
    a.lin.2 == b.lin.2 && Terms.same a.lin.1 b.lin.1
