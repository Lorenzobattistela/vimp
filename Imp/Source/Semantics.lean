import Imp.Source.Syntax

-- IMP semantics: evaluators for
-- expressions, and big-step
-- execution of commands.

def Arithmetic.eval (s : State) (a : Arithmetic) : Nat := match a with
    | num n => n
    | var nam => s nam
    | add a b => (Arithmetic.eval s a) + (Arithmetic.eval s b)
    | sub a b => (Arithmetic.eval s a) - (Arithmetic.eval s b)
    | mul a b => (Arithmetic.eval s a) * (Arithmetic.eval s b)

def Boolean.eval (s : State) (b : Boolean) : Bool :=
    match b with
    | tru => true
    | fal => false
    | eq a b => (Arithmetic.eval s a) = (Arithmetic.eval s b)
    | leq a b => (Arithmetic.eval s a) <= (Arithmetic.eval s b)
    | not a => if (Boolean.eval s a) = true then false else true
    | and a b => (Boolean.eval s a) && (Boolean.eval s b)

-- Big-step semantics.
-- ⟨c, σ⟩ ⇒ σ' means: running c
-- from state σ ends in σ'.
-- Premises above the line,
-- conclusion below.
inductive Exec : Program → State → State → Prop where
    --   skip:
    --   ─────────────
    --   ⟨skip, σ⟩ ⇒ σ
    | skip (s : State) : Exec .skip s s

    -- assign:
    --   ──────────────────
    --   ⟨x := a, σ⟩
    --   ⇒ σ[x ↦ aeval a σ]
    | assign (s : State) (name : String) (val : Arithmetic) :
     Exec (.assign name val) s (State.set s name (Arithmetic.eval s val))

    -- seq:
    --   ⟨c₁, σ⟩ ⇒ σ₁
    --   ⟨c₂, σ₁⟩ ⇒ σ₂
    --   ─────────────────
    --   ⟨c₁ ; c₂, σ⟩ ⇒ σ₂
    | seq (s s1 s2 : State) (c1 : Command) (c2 : Command) :
        Exec c1 s s1 →
        Exec c2 s1 s2 →
        Exec (.seq c1 c2) s s2

    -- if-true:
    --   beval b σ = true
    --   ⟨c₁, σ⟩ ⇒ σ'
    --   ─────────────────
    --   ⟨if b then c₁
    --    else c₂, σ⟩ ⇒ σ'
    | ifTrue (s s': State) (b : Boolean) (c1 c2 : Command) :
        Boolean.eval s b = true →
        Exec c1 s s' →
        Exec (.ifte b c1 c2) s s'

    -- if-false:
    --   beval b σ = false
    --   ⟨c₂, σ⟩ ⇒ σ'
    --   ─────────────────
    --   ⟨if b then c₁
    --    else c₂, σ⟩ ⇒ σ'
    | ifFalse (s s' : State) (b : Boolean) (c1 c2 : Command) :
        Boolean.eval s b = false →
        Exec c2 s s' →
        Exec (.ifte b c1 c2) s s'


    -- while-false:
    --   beval b σ = false
    --   ─────────────────────
    --   ⟨while b do c, σ⟩ ⇒ σ
    | whileFalse (s : State) (b : Boolean) (c : Command) :
        Boolean.eval s b = false →
        Exec (.whil b c) s s

    -- while-true:
    --   beval b σ = true
    --   ⟨c, σ⟩ ⇒ σ₁
    --   ⟨while b do c, σ₁⟩
    --     ⇒ σ₂
    --   ──────────────────────
    --   ⟨while b do c, σ⟩ ⇒ σ₂
    | whileTrue (s s1 s2 : State) (b : Boolean) (c : Command) :
        Boolean.eval s b = true →
        Exec c s s1 →
        Exec (.whil b c) s1 s2 →
        Exec (.whil b c) s s2
