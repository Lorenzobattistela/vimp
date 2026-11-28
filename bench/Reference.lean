import Imp.Source.Semantics

-- A plain IMP interpreter with
-- fuel, used only to compute the
-- expected results of the
-- benchmarks. It never looks at
-- compiled code, so it can't be
-- fooled by a compiler bug.
--
-- fuel goes down by one per loop
-- iteration. none = fuel ran out.
def Command.interp :
    Nat → Command → State → Option State
    | 0, _, _ => none

    | _ + 1, .skip, s => some s

    | _ + 1, .assign x a, s =>
        some (State.set s x (Arithmetic.eval s a))

    | fuel + 1, .seq c₁ c₂, s =>
        match Command.interp (fuel + 1) c₁ s with
        | some s₁ => Command.interp (fuel + 1) c₂ s₁
        | none    => none

    | fuel + 1, .ifte b c₁ c₂, s =>
        if Boolean.eval s b
        then Command.interp (fuel + 1) c₁ s
        else Command.interp (fuel + 1) c₂ s

    | fuel + 1, .whil b c, s =>
        if Boolean.eval s b
        then match Command.interp fuel c s with
             | some s₁ => Command.interp fuel (.whil b c) s₁
             | none    => none
        else some s
