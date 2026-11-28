import bench.Lang

-- The benchmark programs.
--
-- Every program reads its inputs
-- from the initial state, so a
-- compiler can't just compute
-- the answer at compile time.
-- Each one runs on several
-- inputs.
--
-- Groups:
--   loops       simple counting
--               loops
--   nested      inner loop
--               dominates
--   arith       constants and
--               identities to fold
--   branch      nested ifs and
--               boolean chains
--   redundant   dead code and
--               useless writes
--   open        loops that can't
--               be replaced by a
--               closed form (exit
--               depends on data,
--               step isn't 1, body
--               branches, ...)

open Bench

structure Benchmark where
    name    : String
    group   : String
    program : Command
    inputs  : List (List (String × Nat))
    outputs : List String

-- ---------------------------
-- loops
-- ---------------------------

-- while 0 < n: n := n - 1
def countdown : Benchmark where
    name    := "countdown"
    group   := "loops"
    program := block [
        loop (lt 0 (v "n"))
            (asg "n" (v "n" - 1))
    ]
    inputs  := [[("n", 0)], [("n", 10)], [("n", 200)]]
    outputs := ["n"]

-- r := n!
def factorial : Benchmark where
    name    := "factorial"
    group   := "loops"
    program := block [
        asg "r" 1,
        loop (lt 0 (v "n")) (block [
            asg "r" (v "r" * v "n"),
            asg "n" (v "n" - 1)
        ])
    ]
    inputs  := [[("n", 0)], [("n", 1)], [("n", 5)], [("n", 12)]]
    outputs := ["r"]

-- s := 1 + 2 + ... + n
def sumTo : Benchmark where
    name    := "sum_to"
    group   := "loops"
    program := block [
        asg "s" 0,
        asg "i" 1,
        loop (le (v "i") (v "n")) (block [
            asg "s" (v "s" + v "i"),
            asg "i" (v "i" + 1)
        ])
    ]
    inputs  := [[("n", 0)], [("n", 10)], [("n", 100)]]
    outputs := ["s"]

-- a := fib(n), iteratively
def fibonacci : Benchmark where
    name    := "fibonacci"
    group   := "loops"
    program := block [
        asg "a" 0,
        asg "b" 1,
        asg "i" 0,
        loop (lt (v "i") (v "n")) (block [
            asg "t" (v "a" + v "b"),
            asg "a" (v "b"),
            asg "b" (v "t"),
            asg "i" (v "i" + 1)
        ])
    ]
    inputs  := [[("n", 0)], [("n", 1)], [("n", 10)], [("n", 30)]]
    outputs := ["a"]

-- r := b ^ e
def power : Benchmark where
    name    := "power"
    group   := "loops"
    program := block [
        asg "r" 1,
        loop (lt 0 (v "e")) (block [
            asg "r" (v "r" * v "b"),
            asg "e" (v "e" - 1)
        ])
    ]
    inputs  := [
        [("b", 2), ("e", 10)],
        [("b", 3), ("e", 5)],
        [("b", 7), ("e", 0)],
        [("b", 1), ("e", 50)]
    ]
    outputs := ["r"]

-- r := a * b, by repeated
-- addition
def mulByAdd : Benchmark where
    name    := "mul_by_add"
    group   := "loops"
    program := block [
        asg "r" 0,
        asg "i" 0,
        loop (lt (v "i") (v "b")) (block [
            asg "r" (v "r" + v "a"),
            asg "i" (v "i" + 1)
        ])
    ]
    inputs  := [
        [("a", 6), ("b", 7)],
        [("a", 0), ("b", 9)],
        [("a", 12), ("b", 12)],
        [("a", 3), ("b", 40)]
    ]
    outputs := ["r"]

-- ---------------------------
-- nested
-- ---------------------------

-- c := number of primes ≤ n,
-- by trial division. IMP has
-- no mod, so k mod d is done
-- by repeated subtraction.
def primes : Benchmark where
    name    := "primes"
    group   := "nested"
    program := block [
        asg "c" 0,
        asg "k" 2,
        loop (le (v "k") (v "n")) (block [
            asg "p" 1,
            asg "d" 2,
            loop (.and (le (v "d" * v "d") (v "k"))
                       (eq (v "p") 1)) (block [
                -- m := k mod d
                asg "m" (v "k"),
                loop (le (v "d") (v "m"))
                    (asg "m" (v "m" - v "d")),
                ifThen (eq (v "m") 0) (asg "p" 0),
                asg "d" (v "d" + 1)
            ]),
            asg "c" (v "c" + v "p"),
            asg "k" (v "k" + 1)
        ])
    ]
    inputs  := [[("n", 10)], [("n", 30)], [("n", 60)]]
    outputs := ["c"]

-- r := ⌊√n⌋, by counting up
def isqrt : Benchmark where
    name    := "isqrt"
    group   := "nested"
    program := block [
        asg "r" 0,
        loop (le ((v "r" + 1) * (v "r" + 1)) (v "n"))
            (asg "r" (v "r" + 1))
    ]
    inputs  := [[("n", 0)], [("n", 15)], [("n", 16)], [("n", 200)], [("n", 1000)]]
    outputs := ["r"]

-- steps := Collatz steps from n
-- down to 1. Halving is an
-- inner loop (no div in IMP).
-- Needs n ≥ 1.
def collatz : Benchmark where
    name    := "collatz"
    group   := "nested"
    program := block [
        asg "steps" 0,
        loop (ne (v "n") 1) (block [
            -- h := ⌊n / 2⌋
            asg "h" 0,
            loop (le (2 * (v "h" + 1)) (v "n"))
                (asg "h" (v "h" + 1)),
            ifElse (eq (2 * v "h") (v "n"))
                (asg "n" (v "h"))
                (asg "n" (3 * v "n" + 1)),
            asg "steps" (v "steps" + 1)
        ])
    ]
    inputs  := [[("n", 1)], [("n", 6)], [("n", 7)], [("n", 12)]]
    outputs := ["steps"]

-- s := Σ i*j for i, j < n
def nestedLoops : Benchmark where
    name    := "nested_loops"
    group   := "nested"
    program := block [
        asg "s" 0,
        asg "i" 0,
        loop (lt (v "i") (v "n")) (block [
            asg "j" 0,
            loop (lt (v "j") (v "n")) (block [
                asg "s" (v "s" + v "i" * v "j"),
                asg "j" (v "j" + 1)
            ]),
            asg "i" (v "i" + 1)
        ])
    ]
    inputs  := [[("n", 0)], [("n", 5)], [("n", 10)], [("n", 20)]]
    outputs := ["s"]

-- ---------------------------
-- arith
-- ---------------------------

-- g := gcd(a, b), by
-- subtraction. Needs a, b ≥ 1.
def gcd : Benchmark where
    name    := "gcd"
    group   := "arith"
    program := block [
        loop (ne (v "a") (v "b"))
            (ifElse (le (v "a") (v "b"))
                (asg "b" (v "b" - v "a"))
                (asg "a" (v "a" - v "b"))),
        asg "g" (v "a")
    ]
    inputs  := [
        [("a", 48), ("b", 18)],
        [("a", 17), ("b", 5)],
        [("a", 100), ("b", 75)],
        [("a", 1), ("b", 30)]
    ]
    outputs := ["g"]

-- A loop body full of constant
-- subexpressions and identities
-- (x * 1, y - 0, x * 0, ...).
def constExpr : Benchmark where
    name    := "const_expr"
    group   := "arith"
    program := block [
        asg "acc" 0,
        asg "i" 0,
        loop (lt (v "i") (v "n")) (block [
            asg "acc" (v "acc"
                + (v "x" * 1 + 0) * (2 + 3)
                + (v "y" - 0) * (4 * 5)
                - v "x" * 0
                + (10 - 3 - 7)),
            asg "t" ((1 + 2) * (3 + 4) * v "x"),
            asg "acc" (v "acc" + v "t" - v "t"),
            asg "i" (v "i" + 1)
        ])
    ]
    inputs  := [
        [("n", 0), ("x", 5), ("y", 5)],
        [("n", 10), ("x", 3), ("y", 4)],
        [("n", 50), ("x", 7), ("y", 1)]
    ]
    outputs := ["acc"]

-- No loops: a chain of
-- assignments, each using the
-- ones before.
def straightLine : Benchmark where
    name    := "straight_line"
    group   := "arith"
    program := block [
        asg "a" (v "x" + v "y"),
        asg "b" (v "a" * v "a" - v "x"),
        asg "c" (v "b" + v "a" * 2 + 0),
        asg "d" ((v "c" - v "b") * (v "a" + 1)),
        asg "e" (v "d" * 1 + v "c" * 0 + (5 - 5)),
        asg "r" (v "a" + v "b" + v "c" + v "d" + v "e")
    ]
    inputs  := [
        [("x", 0), ("y", 0)],
        [("x", 3), ("y", 4)],
        [("x", 10), ("y", 1)]
    ]
    outputs := ["r"]

-- ---------------------------
-- branch
-- ---------------------------

-- For each i < n: clamp i into
-- [lo, hi], take max(a, i),
-- count i in range. Nested ifs
-- and an and-condition.
def clampMax : Benchmark where
    name    := "clamp_max"
    group   := "branch"
    program := block [
        asg "acc" 0,
        asg "i" 0,
        loop (lt (v "i") (v "n")) (block [
            ifElse (le (v "i") (v "lo"))
                (asg "w" (v "lo"))
                (ifElse (le (v "hi") (v "i"))
                    (asg "w" (v "hi"))
                    (asg "w" (v "i"))),
            ifThen (.and (le (v "lo") (v "i"))
                         (le (v "i") (v "hi")))
                (asg "acc" (v "acc" + 1)),
            ifElse (le (v "a") (v "i"))
                (asg "m" (v "i"))
                (asg "m" (v "a")),
            asg "acc" (v "acc" + v "w" + v "m"),
            asg "i" (v "i" + 1)
        ])
    ]
    inputs  := [
        [("n", 20), ("lo", 5), ("hi", 12), ("a", 8)],
        [("n", 50), ("lo", 0), ("hi", 49), ("a", 25)],
        [("n", 30), ("lo", 10), ("hi", 10), ("a", 0)]
    ]
    outputs := ["acc"]

-- Conditions built from long
-- chains: or, double not,
-- and with true, ...
def boolChain : Benchmark where
    name    := "bool_chain"
    group   := "branch"
    program := block [
        asg "c" 0,
        asg "i" 0,
        loop (.and (lt (v "i") (v "n"))
                   (.and .tru (.not .fal))) (block [
            ifThen (orb (eq (v "i") 3)
                        (orb (eq (v "i") 7) (eq (v "i") 11)))
                (asg "c" (v "c" + 10)),
            ifThen (.not (.not (le (v "i") 5)))
                (asg "c" (v "c" + 1)),
            ifThen (.and (ne (v "i") 0)
                         (.not (eq (v "i") 1)))
                (asg "c" (v "c" + 2)),
            asg "i" (v "i" + 1)
        ])
    ]
    inputs  := [[("n", 0)], [("n", 12)], [("n", 40)]]
    outputs := ["c"]

-- ---------------------------
-- redundant
-- ---------------------------

-- A loop body padded with code
-- that does nothing: constant
-- conditions, x := x,
-- overwritten writes, skips.
def deadCode : Benchmark where
    name    := "dead_code"
    group   := "redundant"
    program := block [
        asg "s" 0,
        asg "i" 0,
        loop (lt (v "i") (v "n")) (block [
            ifElse .fal
                (asg "s" (v "s" + 1000))
                .skip,
            loop .fal (asg "s" (v "s" + 1)),
            asg "x" (v "x"),
            asg "t" 1,
            asg "t" 2,
            asg "t" (v "i"),
            .skip,
            .skip,
            ifElse .tru
                (asg "s" (v "s" + v "t"))
                (asg "s" 0),
            asg "i" (v "i" + 1)
        ])
    ]
    inputs  := [[("n", 0)], [("n", 10)], [("n", 100)]]
    outputs := ["s"]

-- ---------------------------
-- open
-- ---------------------------
-- Loops with no closed form in
-- this language: the exit test
-- depends on what the body
-- computes, the counter doesn't
-- move by 1, or the body
-- branches. A compiler has to
-- run them.

-- k := how many terms of
-- 1 + 2 + 3 + ... stay ≤ n.
-- The exit depends on the sum.
def triangle : Benchmark where
    name    := "triangle"
    group   := "open"
    program := block [
        asg "k" 0,
        asg "s" 0,
        loop (le (v "s" + v "k" + 1) (v "n")) (block [
            asg "k" (v "k" + 1),
            asg "s" (v "s" + v "k")
        ])
    ]
    inputs  := [[("n", 0)], [("n", 10)], [("n", 100)], [("n", 5000)]]
    outputs := ["k", "s"]

-- s := 0 + 2 + 4 + ... below n.
-- Step 2, and the counter is
-- accumulated.
def stepTwo : Benchmark where
    name    := "step_two"
    group   := "open"
    program := block [
        asg "s" 0,
        asg "i" 0,
        loop (lt (v "i") (v "n")) (block [
            asg "s" (v "s" + v "i"),
            asg "i" (v "i" + 2)
        ])
    ]
    inputs  := [[("n", 0)], [("n", 9)], [("n", 100)], [("n", 401)]]
    outputs := ["s", "i"]

-- c := ⌊log₂ n⌋ + 1 (n ≥ 1):
-- the counter doubles.
def log2 : Benchmark where
    name    := "log2"
    group   := "open"
    program := block [
        asg "c" 0,
        asg "p" 1,
        loop (le (v "p") (v "n")) (block [
            asg "p" (v "p" * 2),
            asg "c" (v "c" + 1)
        ])
    ]
    inputs  := [[("n", 1)], [("n", 100)], [("n", 1000000)]]
    outputs := ["c", "p"]

-- A counting loop whose body
-- branches on the counter.
def branchLoop : Benchmark where
    name    := "branch_loop"
    group   := "open"
    program := block [
        asg "a" 0,
        asg "b" 0,
        asg "i" 0,
        loop (lt (v "i") (v "n")) (block [
            ifElse (le (v "i") (v "k"))
                (asg "a" (v "a" + 3))
                (asg "b" (v "b" + v "i")),
            asg "i" (v "i" + 1)
        ])
    ]
    inputs  := [
        [("n", 0), ("k", 5)],
        [("n", 30), ("k", 10)],
        [("n", 100), ("k", 99)],
        [("n", 100), ("k", 0)]
    ]
    outputs := ["a", "b"]

-- s := sum of the decimal digits
-- of n. Division by 10 is an
-- inner loop of subtractions.
def digitSum : Benchmark where
    name    := "digit_sum"
    group   := "open"
    program := block [
        asg "s" 0,
        loop (lt 0 (v "n")) (block [
            -- q, r := n / 10, n % 10
            asg "q" 0,
            asg "r" (v "n"),
            loop (le 10 (v "r")) (block [
                asg "r" (v "r" - 10),
                asg "q" (v "q" + 1)
            ]),
            asg "s" (v "s" + v "r"),
            asg "n" (v "q")
        ])
    ]
    inputs  := [[("n", 0)], [("n", 7)], [("n", 1234)], [("n", 4321)]]
    outputs := ["s"]

-- r := b^e mod m, reducing after
-- every multiply. The reduction
-- is a loop of subtractions.
-- Needs m ≥ 1.
def modPow : Benchmark where
    name    := "mod_pow"
    group   := "open"
    program := block [
        asg "r" 1,
        loop (lt 0 (v "e")) (block [
            asg "r" (v "r" * v "b"),
            loop (le (v "m") (v "r"))
                (asg "r" (v "r" - v "m")),
            asg "e" (v "e" - 1)
        ])
    ]
    inputs  := [
        [("b", 2), ("e", 10), ("m", 1000)],
        [("b", 7), ("e", 13), ("m", 11)],
        [("b", 3), ("e", 40), ("m", 50)]
    ]
    outputs := ["r"]

-- Every benchmark, in the order
-- they are reported.
def benchmarks : List Benchmark := [
    countdown, factorial, sumTo, fibonacci, power, mulByAdd,
    primes, isqrt, collatz, nestedLoops,
    gcd, constExpr, straightLine,
    clampMax, boolChain,
    deadCode,
    triangle, stepTwo, log2, branchLoop, digitSum, modPow
]
