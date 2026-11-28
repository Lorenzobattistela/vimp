import Imp.Source.Syntax

-- Machine syntax: instructions
-- and configurations.

structure Config where
    pc    : Int
    stack : List Nat
    store : State

inductive MachineInstruction where
    | ldn : Nat → MachineInstruction
    | ldv : String → MachineInstruction
    | str : String → MachineInstruction
    | add : MachineInstruction
    | sub : MachineInstruction
    | mul : MachineInstruction
    | jmp : Int → MachineInstruction
    | jeq : Int → MachineInstruction
    | jne : Int → MachineInstruction
    | jle : Int → MachineInstruction
    | jgt : Int → MachineInstruction
