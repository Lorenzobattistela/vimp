import bench.Programs
import bench.Reference
import Imp.Compiler.Compile
import Imp.Machine.Run

-- Runs every benchmark on every
-- input, and reports machine
-- steps and code size.
--
-- Each run is also checked: the
-- machine must halt with an
-- empty stack, and the output
-- variables must match the
-- reference interpreter.
--
-- lake exe bench          table
-- lake exe bench --json   JSON

-- Machine step limit per run.
def machineFuel : Nat := 50000000

-- Loop-iteration limit for the
-- reference interpreter.
def refFuel : Nat := 1000000

-- Inputs → initial state.
-- Unlisted variables are 0.
def initState (inputs : List (String × Nat)) : State :=
    fun x => match inputs.find? (·.1 == x) with
        | some (_, n) => n
        | none        => 0

-- One run of one benchmark.
structure RunReport where
    inputs  : List (String × Nat)
    outputs : List (String × Nat)
    steps   : Nat
    ok      : Bool
    note    : String

-- One benchmark: code size and
-- all its runs.
structure BenchReport where
    name  : String
    group : String
    size  : Nat
    runs  : List RunReport

def runOne (b : Benchmark) (code : List MachineInstruction)
    (inputs : List (String × Nat)) : RunReport :=
    let s0  := initState inputs
    let r   := run code machineFuel ⟨0, [], s0⟩ 0
    let got := b.outputs.map fun x => (x, r.final.store x)
    let (ok, note) :=
        match r.status, Command.interp refFuel b.program s0 with
        | .stuck, _      => (false, "machine got stuck")
        | .outOfFuel, _  => (false, "machine ran out of fuel")
        | .halted, none  => (false, "reference ran out of fuel")
        | .halted, some s =>
            if !r.final.stack.isEmpty
            then (false, "stack not empty at the end")
            else if b.outputs.all (fun x => r.final.store x == s x)
            then (true, "")
            else (false, "wrong output")
    { inputs, outputs := got, steps := r.steps, ok, note }

def benchOne (b : Benchmark) : BenchReport :=
    let code := b.program.compile
    {
        name  := b.name,
        group := b.group,
        size  := code.length,
        runs  := b.inputs.map (runOne b code),
    }

def totalSteps (rs : List BenchReport) : Nat :=
    rs.foldl (fun acc b => acc + b.runs.foldl (· + ·.steps) 0) 0

def totalSize (rs : List BenchReport) : Nat :=
    rs.foldl (· + ·.size) 0

def allOk (rs : List BenchReport) : Bool :=
    rs.all fun b => b.runs.all (·.ok)

-- ---------------------------
-- Output: table
-- ---------------------------

def padR (s : String) (n : Nat) : String :=
    s ++ String.ofList (List.replicate (n - s.length) ' ')

def padL (s : String) (n : Nat) : String :=
    String.ofList (List.replicate (n - s.length) ' ') ++ s

def showPairs (ps : List (String × Nat)) : String :=
    ", ".intercalate (ps.map fun (x, n) => s!"{x}={n}")

def printTable (rs : List BenchReport) : IO Unit := do
    IO.println s!"{padR "benchmark" 15}{padR "group" 11}{padL "size" 5}{padL "steps" 10}  inputs → outputs"
    for b in rs do
        for r in b.runs do
            let mark := if r.ok then "" else s!"   FAIL: {r.note}"
            IO.println s!"{padR b.name 15}{padR b.group 11}{padL (toString b.size) 5}{padL (toString r.steps) 10}  {showPairs r.inputs} → {showPairs r.outputs}{mark}"
    IO.println ""
    IO.println s!"total steps: {totalSteps rs}"
    IO.println s!"total size:  {totalSize rs}"
    IO.println s!"all correct: {allOk rs}"

-- ---------------------------
-- Output: JSON
-- ---------------------------

def jsonStr (s : String) : String :=
    "\"" ++ s ++ "\""

def jsonObj (ps : List (String × Nat)) : String :=
    "{" ++ ", ".intercalate (ps.map fun (x, n) => s!"{jsonStr x}: {n}") ++ "}"

def jsonRun (r : RunReport) : String :=
    s!"\{\"inputs\": {jsonObj r.inputs}, \"outputs\": {jsonObj r.outputs}, \"steps\": {r.steps}, \"ok\": {r.ok}, \"note\": {jsonStr r.note}}"

def jsonBench (b : BenchReport) : String :=
    s!"    \{\"name\": {jsonStr b.name}, \"group\": {jsonStr b.group}, \"size\": {b.size}, \"runs\": [" ++
    ", ".intercalate (b.runs.map jsonRun) ++ "]}"

def printJson (rs : List BenchReport) : IO Unit := do
    IO.println "{"
    IO.println s!"  \"total_steps\": {totalSteps rs},"
    IO.println s!"  \"total_size\": {totalSize rs},"
    IO.println s!"  \"all_ok\": {allOk rs},"
    IO.println "  \"benchmarks\": ["
    IO.println (",\n".intercalate (rs.map jsonBench))
    IO.println "  ]"
    IO.println "}"

def main (args : List String) : IO UInt32 := do
    let rs := benchmarks.map benchOne
    if args.contains "--json"
    then printJson rs
    else printTable rs
    return if allOk rs then 0 else 1
