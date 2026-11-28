-- IMP syntax: expressions,
-- commands, and the state they
-- read and write.
abbrev State : Type := String → Nat

def State.set (s : State) (key : String) (val : Nat) : State :=
    fun y =>
        if y = key
        then val
        else s y

-- a ::= n | x | a + a | a - a | a * a
--   (arithmetic expressions)
inductive Arithmetic : Type where
    | num : Nat        → Arithmetic
    | var : String     → Arithmetic
    | add : Arithmetic → Arithmetic → Arithmetic
    | sub : Arithmetic → Arithmetic → Arithmetic
    | mul : Arithmetic → Arithmetic → Arithmetic

--   b ::= true | false | a = a | a ≤ a | ¬b | b ∧ b
--   (boolean expressions)
inductive Boolean : Type where
    | tru  : Boolean
    | fal : Boolean
    | eq : Arithmetic → Arithmetic → Boolean
    | leq : Arithmetic → Arithmetic → Boolean
    | not : Boolean → Boolean
    | and : Boolean → Boolean → Boolean

-- c ::=   skip
--       | x := a
--       | c ; c
--       | if b then c else c
--       | while b do c
inductive Command : Type where
    | skip : Command
    | assign : String → Arithmetic → Command
    | seq : Command → Command → Command
    | ifte : Boolean → Command → Command → Command
    | whil : Boolean → Command  → Command

open Command

abbrev Program := Command
