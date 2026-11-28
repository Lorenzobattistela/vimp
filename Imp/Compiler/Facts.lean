import Imp.Source.Syntax
import Imp.Compiler.Peel

-- Facts from conditions, with
-- tail duplication, a source
-- pass.
--
-- A fact is a comparison known
-- to hold: a = b, a ≤ b, or the
-- negation of one. A branch of
-- if b learns b (or ¬b); a loop
-- body learns its condition,
-- the code after a loop learns
-- its negation. Facts are
-- dropped once a variable they
-- read is written, except a
-- lower bound n ≤ x where x
-- is only raised (x := x + a).
--
-- Known facts decide other
-- comparisons: ¬(i ≤ lo) gives
-- lo ≤ i, ¬(i ≤ 5) gives
-- i ≠ 0, ... Also one step on:
-- k ≤ n and n ≤ 31 give
-- k ≤ 31. In a ∧ b, b is
-- decided knowing a too.
--
-- if b then c₁ else c₂ ; r
-- becomes
-- if b then c₁ ; r
--      else c₂ ; r
-- when each copy of r, under
-- its branch's facts, gets
-- smaller (and the copies stay
-- small). A loop whose test the
-- facts make false is dropped.

open Arithmetic Boolean Command

-- Variables a reads.
def Arithmetic.vars : Arithmetic → List String
    | num _ => []
    | var x => [x]
    | add a b => a.vars ++ b.vars
    | sub a b => a.vars ++ b.vars
    | mul a b => a.vars ++ b.vars

def Boolean.vars : Boolean → List String
    | tru => []
    | fal => []
    | eq a b => a.vars ++ b.vars
    | leq a b => a.vars ++ b.vars
    | not b => b.vars
    | and a b => a.vars ++ b.vars

-- Facts learned when b has the
-- value v.
def Boolean.learn : Boolean → Bool → List Boolean
    | eq a b, true => [eq a b]
    | eq a b, false => [not (eq a b)]
    | leq a b, true => [leq a b]
    | leq a b, false => [not (leq a b)]
    | not b, v => b.learn (!v)
    | and a b, true => a.learn true ++ b.learn true
    | _, _ => []

-- A range test: b true iff
-- lo ≤ x and (x ≤ hi, if hi
-- is given).
def Boolean.range? : Boolean →
        Option (Arithmetic × Nat × Option Nat)
    | eq x (num n) => some (x, n, some n)
    | eq (num n) x => some (x, n, some n)
    | leq x (num n) => some (x, 0, some n)
    | leq (num n) x => some (x, n, none)
    | not (leq x (num n)) => some (x, n + 1, none)
    | not (leq (num n) x) =>
        if n = 0 then some (x, 1, some 0)
        else some (x, 0, some (n - 1))
    | _ => none

-- Range [l1, h1] inside
-- [l2, h2]?
def Range.sub (l1 : Nat) (h1 : Option Nat)
        (l2 : Nat) (h2 : Option Nat) : Bool :=
    l2 ≤ l1 &&
    match h1, h2 with
    | _, none => true
    | some a, some b => a ≤ b
    | none, some _ => false

-- No overlap?
def Range.apart (l1 : Nat) (h1 : Option Nat)
        (l2 : Nat) (h2 : Option Nat) : Bool :=
    (match h1 with
     | some a => a < l2
     | none => false) ||
    (match h2 with
     | some b => b < l1
     | none => false)

-- Fact f true: what is q?
-- From the shapes of f and q.
def Boolean.rel (f q : Boolean) : Option Bool :=
    match f, q with
    | eq a b, leq c d =>
        if (a = c ∧ b = d) ∨ (a = d ∧ b = c)
        then some true else none
    | not (leq a b), leq c d =>
        if a = d ∧ b = c then some true else none
    | eq a b, eq c d =>
        if a = d ∧ b = c then some true else none
    | not (eq a b), eq c d =>
        if a = d ∧ b = c then some false else none
    | not (leq a b), eq c d =>
        if (a = c ∧ b = d) ∨ (a = d ∧ b = c)
        then some false else none
    | _, _ => none

-- From ranges of one value.
def Boolean.inRange (f q : Boolean) : Option Bool :=
    match f.range?, q.range? with
    | some (x, l1, h1), some (y, l2, h2) =>
        if x = y then
            if Range.sub l1 h1 l2 h2 then some true
            else if Range.apart l1 h1 l2 h2
            then some false
            else none
        else none
    | _, _ => none

def Boolean.implies (f q : Boolean) : Option Bool :=
    if f = q then some true
    else if f = not q then some false
    else
    match f.rel q with
    | some v => some v
    | none => f.inRange q

-- The value F gives q, if any.
def Boolean.known (F : List Boolean) (q : Boolean) : Option Bool :=
    match F with
    | [] => none
    | f :: F =>
        match f.implies q with
        | some v => some v
        | none => known F q

-- Upper bounds from G: a ≤ h
-- for each y ≤ h in G.
def Facts.ups (a : Arithmetic) (y : String) :
        List Boolean → List Boolean
    | [] => []
    | g :: G =>
        match g.range? with
        | some (var z, _, some h) =>
            if z = y then leq a (num h) :: Facts.ups a y G
            else Facts.ups a y G
        | _ => Facts.ups a y G

-- Facts one step on: a ≤ y in
-- F and y ≤ h in G give a ≤ h.
def Facts.chain (G : List Boolean) : List Boolean → List Boolean
    | [] => []
    | leq a (var y) :: F => Facts.ups a y G ++ Facts.chain G F
    | _ :: F => Facts.chain G F

-- b with comparisons that F
-- decides replaced by tru/fal.
-- Facts one step on help, and
-- in a ∧ b, a holds for b.
def Boolean.dec (F : List Boolean) : Boolean → Boolean
    | tru => tru
    | fal => fal
    | not b => mkNot (b.dec F)
    | and a b => mkAnd (a.dec F) (b.dec (F ++ a.learn true))
    | b =>
        match known (F ++ Facts.chain F F) b with
        | some true => tru
        | some false => fal
        | none => b

-- Does c only ever raise x?
-- Its writes to x are all
-- x := x + a.
def Command.ups (x : String) : Command → Bool
    | skip => true
    | assign y (add (var z) _) => !(x == y) || x == z
    | assign y _ => !(x == y)
    | seq c1 c2 => c1.ups x && c2.ups x
    | ifte _ c1 c2 => c1.ups x && c2.ups x
    | whil _ c => c.ups x

-- Does f survive c? Yes if c
-- writes nothing f reads, or f
-- is a lower bound n ≤ x and c
-- only raises x.
def Facts.keeps (c : Command) : Boolean → Bool
    | leq (num _) (var x) => c.ups x
    | .not (leq (var x) (num _)) => c.ups x
    | f => f.vars.all fun y => !c.writes y

-- F without facts c may break.
def Facts.kill (F : List Boolean) (c : Command) : List Boolean :=
    F.filter (Facts.keeps c)

-- Values the facts F give: x
-- with x = n in F.
def Facts.val : List Boolean → Env
    | [], _ => none
    | Boolean.eq (Arithmetic.var y) (Arithmetic.num n) :: F, x =>
        if y = x then some n else Facts.val F x
    | _ :: F, x => Facts.val F x

-- Facts that hold after c. After
-- x := a, with a not reading x,
-- x = a holds.
def Command.post (F : List Boolean) : Command → List Boolean
    | whil b c => Facts.kill F c ++ b.learn false
    | seq c1 c2 => post (post F c1) c2
    | assign x a =>
        Facts.kill F (assign x a) ++
        (if a.reads x then [] else [eq (var x) a])
    | c => Facts.kill F c

-- Rough code size, to judge a
-- duplication.
def Arithmetic.sz : Arithmetic → Nat
    | add a b => a.sz + b.sz + 1
    | sub a b => a.sz + b.sz + 1
    | mul a b => a.sz + b.sz + 1
    | _ => 1

def Boolean.sz : Boolean → Nat
    | eq a b => a.sz + b.sz + 1
    | leq a b => a.sz + b.sz + 1
    | not b => b.sz
    | and a b => a.sz + b.sz
    | _ => 0

def Command.sz : Command → Nat
    | skip => 0
    | assign _ a => a.sz + 1
    | seq c1 c2 => c1.sz + c2.sz
    | ifte b c1 c2 => b.sz + (c1.sz + c2.sz) / 2 + 1
    | whil b c => b.sz + b.sz + c.sz

-- The pass, under facts F.
def Command.fx (F : List Boolean) : Command → Command
    | seq (ifte b x y) r =>
        match b.dec F with
        | tru => fx F (seq x r)
        | fal => fx F (seq y r)
        | b' =>
            let F1 := F ++ b.learn true
            let F2 := F ++ b.learn false
            let x1 := fx F1 x
            let y1 := fx F2 y
            let r0 := fx (Facts.kill F (ifte b x y)) r
            let p1 := fx F1 (seq x r)
            let p2 := fx F2 (seq y r)
            if p1.sz + p2.sz < x1.sz + y1.sz + 2 * r0.sz ∧
                p1.sz + p2.sz ≤ 80
            then ifte b' p1 p2
            else seq (ifte b' x1 y1) r0
    | seq c1 c2 => seq (fx F c1) (fx (post F c1) c2)
    | ifte b x y =>
        match b.dec F with
        | tru => fx F x
        | fal => fx F y
        | b' => ifte b' (fx (F ++ b.learn true) x)
                    (fx (F ++ b.learn false) y)
    | whil b c =>
        match b.dec F with
        | fal => skip
        | _ =>
            let K := Facts.kill F c
            whil (b.dec K) (fx (K ++ b.learn true) c)
    | c => c
termination_by c => sizeOf c

-- c₁ ; r, with the seqs of c₁
-- moved to the right.
def Command.app : Command → Command → Command
    | seq a b, r => seq a (app b r)
    | c, r => seq c r

-- All seqs to the right:
-- (a ; b) ; c => a ; (b ; c),
-- so an if is seen with the
-- code after it.
def Command.ra : Command → Command
    | seq c1 c2 => app c1.ra c2.ra
    | ifte b c1 c2 => ifte b c1.ra c2.ra
    | whil b c => whil b c.ra
    | c => c

-- Start with no facts.
def Command.facts (c : Command) : Command :=
    c.ra.fx []
