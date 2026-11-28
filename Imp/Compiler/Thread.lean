import Imp.Machine.Semantics

-- Jump threading, a pass on the
-- machine code.
--
-- A jump (jmp, jeq, jne, jle,
-- jgt) by k that lands on
-- jmp k₂ goes by k + k₂ instead,
-- straight to where the jmp
-- would go. This happens where
-- ifs nest: the jmp at the end
-- of an inner then branch lands
-- on the jmp at the end of the
-- outer one.
--
-- Only when the jmp k₂ itself
-- stays (it does not land on a
-- jmp): run the pass again for
-- longer chains.

open MachineInstruction

-- The jmp k₂ at pc i, if it
-- does not land on a jmp.
def Thread.tgt (p : List MachineInstruction) (i : Int) : Option Int :=
    match fetch i p with
    | some (jmp k2) =>
        match fetch (i + k2) p with
        | some (jmp _) => none
        | _ => some k2
    | _ => none

-- k, or k + k₂ if the jump at
-- pc i lands on jmp k₂.
def Thread.off (p : List MachineInstruction) (i : Int) (k : Int) : Int :=
    match Thread.tgt p (i + k) with
    | some k2 => k + k2
    | none => k

-- The instruction at pc i.
def Thread.ins (p : List MachineInstruction) (i : Nat) :
        MachineInstruction → MachineInstruction
    | jmp k => jmp (Thread.off p i k)
    | jeq k => jeq (Thread.off p i k)
    | jne k => jne (Thread.off p i k)
    | jle k => jle (Thread.off p i k)
    | jgt k => jgt (Thread.off p i k)
    | x => x

def Thread.pass (p : List MachineInstruction) : List MachineInstruction :=
    p.mapIdx (Thread.ins p)

-- n passes, for longer chains
-- (each pass shortens a chain
-- of jmps by one).
def Thread.iter : Nat → List MachineInstruction → List MachineInstruction
    | 0, p => p
    | n + 1, p => Thread.iter n (Thread.pass p)
