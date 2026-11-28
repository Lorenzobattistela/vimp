import Imp.Source.Syntax
import Imp.Compiler.Unroll

-- Sinking an assignment into
-- the branches of the if after
-- it, a source pass.
--
--   x := e ; if b then P else Q
-- becomes
--   if b' then (x := e ; P)
--   else (x := e ; Q)
-- with b' = b where x reads e.
-- In each branch x := e moves
-- down past writes, ifs and
-- loops that do not touch x
-- (nor write what e reads), and
-- into ifs, until it meets a
-- write of x:
--   x := e ; x := f
-- becomes x := f where x reads
-- e. So q := 0 ; if b then
-- (q := 1 ; ...) costs nothing
-- on the then side. An if is
-- split only when neither side
-- gets bigger and one gets
-- smaller.

open Arithmetic Boolean Command

-- Does b read x?
def Boolean.reads (x : String) : Boolean → Bool
    | eq a b => a.reads x || b.reads x
    | leq a b => a.reads x || b.reads x
    | not b => b.reads x
    | and a b => a.reads x || b.reads x
    | _ => false

-- Does c read or write x?
def Command.touches (x : String) : Command → Bool
    | skip => false
    | assign y a => y == x || a.reads x
    | seq c1 c2 => c1.touches x || c2.touches x
    | ifte b c1 c2 => b.reads x || c1.touches x || c2.touches x
    | whil b c => b.reads x || c.touches x

-- x := e can move past c: c
-- does not touch x, and does
-- not write what e reads.
def Command.lets (x : String) (e : Arithmetic) (c : Command) : Bool :=
    !c.touches x && e.vars.all fun y => !c.writes y

-- x reads e.
def Sink.sub (x : String) (e : Arithmetic) : Subst :=
    fun y => if y = x then e else var y

-- if b then p else q with
-- x := e in front, sunk if that
-- pays (p', q': the branches
-- with x := e sunk).
def Sink.pick (x : String) (e : Arithmetic) (b : Boolean)
        (p q p' q' : Command) : Command :=
    let b' := (b.sbs (Sink.sub x e)).simp
    let d := e.sz + 1 + b.sz
    if b'.sz + p'.sz ≤ d + p.sz ∧ b'.sz + q'.sz ≤ d + q.sz ∧
        b'.sz + p'.sz + q'.sz < d + d + p.sz + q.sz
    then ifte b' p' q'
    else seq (assign x e) (ifte b p q)

-- x := e in front of c, moved
-- down while it can (fuel n).
def Command.pushIn (x : String) (e : Arithmetic) : Nat → Command → Command
    | 0, c => seq (assign x e) c
    | _ + 1, assign y f =>
        if y = x then assign x (f.sbs (Sink.sub x e)).fold
        else seq (assign x e) (assign y f)
    | n + 1, seq (assign y f) r =>
        if y = x then seq (assign x (f.sbs (Sink.sub x e)).fold) r
        else if !f.reads x && !e.reads y
        then seq (assign y f) (pushIn x e n r)
        else seq (assign x e) (seq (assign y f) r)
    | n + 1, ifte b p q =>
        Sink.pick x e b p q (pushIn x e n p) (pushIn x e n q)
    | n + 1, seq (ifte b p q) r =>
        if Command.lets x e (ifte b p q)
        then seq (ifte b p q) (pushIn x e n r)
        else seq (Sink.pick x e b p q (pushIn x e n p) (pushIn x e n q)) r
    | n + 1, seq (whil b c) r =>
        if Command.lets x e (whil b c)
        then seq (whil b c) (pushIn x e n r)
        else seq (assign x e) (seq (whil b c) r)
    | _ + 1, c => seq (assign x e) c

-- c₁ ; c₂, sinking c₁ if it is
-- an assignment before an if,
-- or if sinking it into c₂
-- makes the code smaller
-- (x := x + 1 ; x := x + 2 is
-- x := x + 3).
def Command.sinkSeq : Command → Command → Command
    | assign x e, ifte b p q => pushIn x e 16 (ifte b p q)
    | assign x e, seq (ifte b p q) r =>
        pushIn x e 16 (seq (ifte b p q) r)
    | assign x e, c2 =>
        let r := pushIn x e 16 c2
        if r.sz < e.sz + 1 + c2.sz then r
        else seq (assign x e) c2
    | c1, c2 => seq c1 c2

-- The pass, bottom-up.
def Command.sink : Command → Command
    | seq c1 c2 => sinkSeq c1.sink c2.sink
    | ifte b c1 c2 => ifte b c1.sink c2.sink
    | whil b c => whil b c.sink
    | c => c
