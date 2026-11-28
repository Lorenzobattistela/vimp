import Imp.Source.Syntax
import Imp.Compiler.Facts
import Imp.Compiler.Sink

-- Threading ifs, a source pass.
--
-- if b then x else y ;
-- if g then X else Y ; r
-- becomes
-- if b then x ; Y
--      else y ; if g X Y ; r
-- when the facts after x make
-- g false (or g true: x ; X),
-- and the branch picked is
-- small. Only that branch is
-- copied, not r. Same for a
-- loop after the if, whose
-- test x makes false: x alone
-- (the loop stays in y's
-- copy). Same for z := e after
-- the if, when the values x
-- gives make e just z (as
-- c := c + p after p := 0):
-- x alone. The copies go at
-- the end of x and y, so an if
-- that ends x is seen with
-- them, and threads too.
--
-- while b do c ; if g X Y ; r
-- becomes
-- if b then c ; while b do c ;
--           if g X Y
--      else Y ; r
-- when b false (the loop never
-- runs) makes g false (or true:
-- X), and c and the if are
-- small. The peeled loop costs
-- no extra test: the first
-- test of the while is the
-- loop's own bottom test.
--
-- Also, as in Command.fx, tests
-- that the facts decide become
-- tru/fal, and facts x = e
-- also put e for x in a test.

open Arithmetic Boolean Command

-- First command of c, and the
-- rest (skip if none).
def Tif.hd : Command → Command
    | seq a _ => a
    | c => c

def Tif.tl : Command → Command
    | seq _ r => r
    | _ => skip

-- The facts x = e in G.
def Tif.eqs : List Boolean → List (String × Arithmetic)
    | [] => []
    | eq (var x) e :: G => (x, e) :: Tif.eqs G
    | _ :: G => Tif.eqs G

-- q with x put as e, for each
-- x = e in L, until G decides
-- it.
def Tif.trys (G : List Boolean) (q : Boolean) :
        List (String × Arithmetic) → Boolean
    | [] => q
    | (x, e) :: L =>
        match ((q.sbs (Sink.sub x e)).simp).dec G with
        | tru => tru
        | fal => fal
        | _ => Tif.trys G q L

-- q decided by G, also after
-- putting in an x = e of G.
def Tif.dec (G : List Boolean) (q : Boolean) : Boolean :=
    match q.dec G with
    | tru => tru
    | fal => fal
    | q0 => Tif.trys G q0 (Tif.eqs G)

-- c under facts G: the branch
-- G picks, if c is an if, its
-- test is decided and that
-- branch is small; skip, if c
-- is a loop whose test G makes
-- false, or z := e with e just
-- z by the values in G. Else
-- c.
def Tif.pick (G : List Boolean) : Command → Command
    | ifte g X Y =>
        match Tif.dec G g with
        | tru => if X.sz ≤ 30 then X else ifte g X Y
        | fal => if Y.sz ≤ 30 then Y else ifte g X Y
        | _ => ifte g X Y
    | whil g X =>
        match Tif.dec G g with
        | fal => skip
        | _ => whil g X
    | assign z e =>
        if (e.subst (Facts.val G)).fold = var z then skip
        else assign z e
    | c => c

-- Sizes, for termination.
theorem Tif.sizeOf_pick (G : List Boolean) (c : Command) :
    sizeOf (Tif.pick G c) ≤ sizeOf c := by
  cases c with
  | ifte g X Y =>
    simp only [Tif.pick]
    split
    · split <;> simp <;> omega
    · split <;> simp <;> omega
    · simp
  | whil g X =>
    simp only [Tif.pick]
    split <;> simp <;> omega
  | assign z e =>
    simp only [Tif.pick]
    split <;> simp <;> omega
  | _ => simp [Tif.pick]

theorem Tif.sizeOf_hd (c : Command) :
    sizeOf (Tif.hd c) ≤ sizeOf c := by
  cases c <;> simp [Tif.hd] <;> omega

theorem Tif.sizeOf_tl (c : Command) :
    sizeOf (Tif.tl c) ≤ sizeOf c := by
  cases c <;> simp [Tif.tl] <;> omega

-- Moving seqs right keeps the
-- size.
theorem Command.sizeOf_app (c r : Command) :
    sizeOf (c.app r) = 1 + sizeOf c + sizeOf r := by
  induction c generalizing r with
  | seq a b _ ihb =>
    simp only [Command.app, Command.seq.sizeOf_spec, ihb]
    omega
  | _ => simp [Command.app]

-- The pass, under facts F.
def Command.tif (F : List Boolean) : Command → Command
    | seq c1 t =>
        match c1 with
        | ifte b x y =>
            let F1 := F ++ b.learn true
            let F2 := F ++ b.learn false
            let h := Tif.hd t
            let h1 := Tif.pick (x.post F1) h
            let h2 := Tif.pick (y.post F2) h
            if h1 = h ∧ h2 = h then
                seq (tif F (ifte b x y))
                    (tif ((ifte b x y).post F) t)
            else
                seq (ifte (Tif.dec F b) (tif F1 (x.app h1))
                        (tif F2 (y.app h2)))
                    (tif (h.post ((ifte b x y).post F))
                        (Tif.tl t))
        | whil b c =>
            let G := F ++ b.learn false
            let h := Tif.hd t
            let h0 := Tif.pick G h
            if h0 = h ∨ c.sz + h.sz > 20 then
                seq (tif F (whil b c))
                    (tif ((whil b c).post F) t)
            else
                let F1 := F ++ b.learn true
                let F3 := (whil b c).post (c.post F1)
                seq (ifte (Tif.dec F b)
                        (seq (tif F1 c)
                            (seq (tif (c.post F1) (whil b c))
                                (tif F3 h)))
                        (tif G h0))
                    (tif (h.post ((whil b c).post F))
                        (Tif.tl t))
        | c1 => seq (tif F c1) (tif (c1.post F) t)
    | ifte b x y =>
        match Tif.dec F b with
        | tru => tif F x
        | fal => tif F y
        | b' => ifte b' (tif (F ++ b.learn true) x)
                    (tif (F ++ b.learn false) y)
    | whil b c =>
        match Tif.dec F b with
        | fal => skip
        | _ =>
            let K := Facts.kill F c
            whil (Tif.dec K b) (tif (K ++ b.learn true) c)
    | c => c
termination_by c => sizeOf c
decreasing_by
    all_goals first
      | (simp_wf; omega)
      | (simp_wf
         have := Command.sizeOf_app x (Tif.pick (x.post (F ++ b.learn true)) (Tif.hd t))
         have := Command.sizeOf_app y (Tif.pick (y.post (F ++ b.learn false)) (Tif.hd t))
         have := Tif.sizeOf_pick (x.post (F ++ b.learn true)) (Tif.hd t)
         have := Tif.sizeOf_pick (y.post (F ++ b.learn false)) (Tif.hd t)
         have := Tif.sizeOf_hd t
         have := Tif.sizeOf_tl t
         omega)
      | (simp_wf
         have := Tif.sizeOf_pick (F ++ b.learn false) (Tif.hd t)
         have := Tif.sizeOf_hd t
         have := Tif.sizeOf_tl t
         omega)

-- Start with no facts.
def Command.tifs (c : Command) : Command :=
    c.ra.tif []
