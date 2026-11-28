import Imp.Source.Semantics
import Imp.Compiler.Compile
import Imp.Proofs.Steps
import Imp.Proofs.Loop
import Imp.Proofs.Peel
import Imp.Proofs.Fold
import Imp.Proofs.Simp
import Imp.Proofs.Facts
import Imp.Proofs.Close
import Imp.Proofs.Split
import Imp.Proofs.Unroll
import Imp.Proofs.Lil
import Imp.Proofs.Prop
import Imp.Proofs.Band
import Imp.Proofs.Sink
import Imp.Proofs.Thread
import Imp.Proofs.Tif

-- Compiler correctness.

-- Helpers.

-- One step is a run.
theorem Correct.one
    {p : List MachineInstruction}
    {c c₁ c' : Config}
    (h : step p c = some c₁)
    (he : c₁ = c') :
    Steps p c c' := by
  subst he
  exact Steps.step p c c₁ c₁ h (Steps.refl p c₁)

-- A run of code placed at offset
-- |P₁| inside a bigger program.
theorem Correct.run
    {p code : List MachineInstruction}
    (P₁ P₂ : List MachineInstruction)
    {pc pc' q q' : Int}
    {st st' : List Nat} {s s' : State}
    (hp : p = P₁ ++ code ++ P₂)
    (hq : q = pc + P₁.length)
    (hq' : q' = pc' + P₁.length)
    (h : Steps code ⟨pc, st, s⟩
      ⟨pc', st', s'⟩) :
    Steps p ⟨q, st, s⟩ ⟨q', st', s'⟩ := by
  subst hp hq hq'
  exact Steps.embed P₁ P₂ h

-- Fetch inside a program.
theorem Correct.fetch_at
    {p : List MachineInstruction}
    (P₁ P₂ : List MachineInstruction)
    (i : MachineInstruction) {q : Int}
    (hp : p = P₁ ++ i :: P₂)
    (hq : q = P₁.length) :
    fetch q p = some i := by
  subst hp hq
  simp [fetch]

-- One step at a known instruction.
theorem Correct.one_at
    {p : List MachineInstruction}
    (P₁ P₂ : List MachineInstruction)
    (i : MachineInstruction) {q : Int}
    {st : List Nat} {s : State} {c' : Config}
    (hp : p = P₁ ++ i :: P₂)
    (hq : q = P₁.length)
    (h : fetch q p = some i →
      step p ⟨q, st, s⟩ = some c') :
    Steps p ⟨q, st, s⟩ c' :=
  Correct.one (h (Correct.fetch_at P₁ P₂ i hp hq)) rfl

-- 3. Arithmetic correctness.
-- C(a), from pc 0 and stack st,
-- ends just past its code with
-- the value of a pushed on st.
-- Store unchanged.
theorem Arithmetic.emit_correct
    (a : Arithmetic)
    (st : List Nat) (s : State) :
    Steps a.emit
      ⟨0, st, s⟩
      ⟨a.emit.length,
       Arithmetic.eval s a :: st, s⟩ := by
  induction a generalizing st with
  | num n =>
    exact Correct.one
      (by simp [Arithmetic.emit, Arithmetic.eval,
        step, fetch, offset]) rfl
  | var x =>
    exact Correct.one
      (by simp [Arithmetic.emit, Arithmetic.eval,
        step, fetch, offset]) rfl
  | add a b iha ihb =>
    simp only [Arithmetic.emit, Arithmetic.eval]
    refine Steps.trans (Correct.run [] (b.emit ++ [.add])
      (by simp) (by simp) rfl (iha st)) ?_
    refine Steps.trans (Correct.run a.emit [.add]
      (by simp) (by simp) rfl (ihb (Arithmetic.eval s a :: st))) ?_
    have hf : fetch
        (↑b.emit.length + ↑a.emit.length)
        (a.emit ++ b.emit ++ [.add]) =
        some .add :=
      Correct.fetch_at (a.emit ++ b.emit) []
        .add (by simp) (by simp; omega)
    refine Correct.one ?_ rfl
    simp only [step, hf]
    simp [offset]
    omega
  | sub a b iha ihb =>
    simp only [Arithmetic.emit, Arithmetic.eval]
    refine Steps.trans (Correct.run [] (b.emit ++ [.sub])
      (by simp) (by simp) rfl (iha st)) ?_
    refine Steps.trans (Correct.run a.emit [.sub]
      (by simp) (by simp) rfl (ihb (Arithmetic.eval s a :: st))) ?_
    have hf : fetch
        (↑b.emit.length + ↑a.emit.length)
        (a.emit ++ b.emit ++ [.sub]) =
        some .sub :=
      Correct.fetch_at (a.emit ++ b.emit) []
        .sub (by simp) (by simp; omega)
    refine Correct.one ?_ rfl
    simp only [step, hf]
    simp [offset]
    omega
  | mul a b iha ihb =>
    simp only [Arithmetic.emit, Arithmetic.eval]
    refine Steps.trans (Correct.run [] (b.emit ++ [.mul])
      (by simp) (by simp) rfl (iha st)) ?_
    refine Steps.trans (Correct.run a.emit [.mul]
      (by simp) (by simp) rfl (ihb (Arithmetic.eval s a :: st))) ?_
    have hf : fetch
        (↑b.emit.length + ↑a.emit.length)
        (a.emit ++ b.emit ++ [.mul]) =
        some .mul :=
      Correct.fetch_at (a.emit ++ b.emit) []
        .mul (by simp) (by simp; omega)
    refine Correct.one ?_ rfl
    simp only [step, hf]
    simp [offset]
    omega

-- With the fold: emit the
-- folded tree, whose value is
-- the same.
theorem Arithmetic.compile_correct
    (a : Arithmetic)
    (st : List Nat) (s : State) :
    Steps a.compile
      ⟨0, st, s⟩
      ⟨a.compile.length,
       Arithmetic.eval s a :: st, s⟩ := by
  have h := Arithmetic.emit_correct a.fold st s
  rw [Arithmetic.fold_eval] at h
  exact h

-- 4. Boolean correctness.
-- B(b, f, k), from pc 0, ends at
--   |B| + k  if eval b = f
--   |B|      otherwise
-- Stack and store unchanged.
theorem Boolean.compile_correct
    (b : Boolean) (f : Bool) (k : Int)
    (st : List Nat) (s : State) :
    Steps (b.compile f k)
      ⟨0, st, s⟩
      ⟨(b.compile f k).length +
         (if Boolean.eval s b = f
          then k else 0),
       st, s⟩ := by
  induction b generalizing f k st with
  | tru =>
    cases f
    · simp [Boolean.compile, Boolean.eval]
      exact Steps.refl _ _
    · refine Correct.one ?_ rfl
      simp [Boolean.compile, Boolean.eval, step,
        fetch, offset]
      omega
  | fal =>
    cases f
    · refine Correct.one ?_ rfl
      simp [Boolean.compile, Boolean.eval, step,
        fetch, offset]
      omega
    · simp [Boolean.compile, Boolean.eval]
      exact Steps.refl _ _
  | eq a b =>
    cases f
    ·
      simp only [Boolean.compile, Boolean.eval,
        Bool.false_eq_true, ↓reduceIte]
      refine Steps.trans (Correct.run [] (b.compile ++ [.jne (k+1)])
        (by simp) (by simp) rfl
        (Arithmetic.compile_correct a st s)) ?_
      refine Steps.trans (Correct.run a.compile [.jne (k+1)]
        (by simp) (by simp) rfl
        (Arithmetic.compile_correct b
          (Arithmetic.eval s a :: st) s)) ?_
      have hf : fetch
          (↑b.compile.length + ↑a.compile.length)
          (a.compile ++ b.compile ++ [.jne (k+1)]) =
          some (.jne (k+1)) :=
        Correct.fetch_at (a.compile ++ b.compile) []
          _ (by simp) (by simp; omega)
      refine Correct.one ?_ rfl
      simp only [step, hf]
      by_cases hxy : Arithmetic.eval s a = Arithmetic.eval s b <;>
        simp [offset, hxy] <;> omega
    ·
      simp only [Boolean.compile, Boolean.eval,
        ↓reduceIte]
      refine Steps.trans (Correct.run [] (b.compile ++ [.jeq (k+1)])
        (by simp) (by simp) rfl
        (Arithmetic.compile_correct a st s)) ?_
      refine Steps.trans (Correct.run a.compile [.jeq (k+1)]
        (by simp) (by simp) rfl
        (Arithmetic.compile_correct b
          (Arithmetic.eval s a :: st) s)) ?_
      have hf : fetch
          (↑b.compile.length + ↑a.compile.length)
          (a.compile ++ b.compile ++ [.jeq (k+1)]) =
          some (.jeq (k+1)) :=
        Correct.fetch_at (a.compile ++ b.compile) []
          _ (by simp) (by simp; omega)
      refine Correct.one ?_ rfl
      simp only [step, hf]
      by_cases hxy : Arithmetic.eval s a = Arithmetic.eval s b <;>
        simp [offset, hxy] <;> omega
  | leq a b =>
    cases f
    ·
      simp only [Boolean.compile, Boolean.eval,
        Bool.false_eq_true, ↓reduceIte]
      refine Steps.trans (Correct.run [] (b.compile ++ [.jgt (k+1)])
        (by simp) (by simp) rfl
        (Arithmetic.compile_correct a st s)) ?_
      refine Steps.trans (Correct.run a.compile [.jgt (k+1)]
        (by simp) (by simp) rfl
        (Arithmetic.compile_correct b
          (Arithmetic.eval s a :: st) s)) ?_
      have hf : fetch
          (↑b.compile.length + ↑a.compile.length)
          (a.compile ++ b.compile ++ [.jgt (k+1)]) =
          some (.jgt (k+1)) :=
        Correct.fetch_at (a.compile ++ b.compile) []
          _ (by simp) (by simp; omega)
      refine Correct.one ?_ rfl
      simp only [step, hf]
      by_cases hxy : Arithmetic.eval s a ≤ Arithmetic.eval s b <;>
        simp [offset, hxy] <;> omega
    ·
      simp only [Boolean.compile, Boolean.eval,
        ↓reduceIte]
      refine Steps.trans (Correct.run [] (b.compile ++ [.jle (k+1)])
        (by simp) (by simp) rfl
        (Arithmetic.compile_correct a st s)) ?_
      refine Steps.trans (Correct.run a.compile [.jle (k+1)]
        (by simp) (by simp) rfl
        (Arithmetic.compile_correct b
          (Arithmetic.eval s a :: st) s)) ?_
      have hf : fetch
          (↑b.compile.length + ↑a.compile.length)
          (a.compile ++ b.compile ++ [.jle (k+1)]) =
          some (.jle (k+1)) :=
        Correct.fetch_at (a.compile ++ b.compile) []
          _ (by simp) (by simp; omega)
      refine Correct.one ?_ rfl
      simp only [step, hf]
      by_cases hxy : Arithmetic.eval s a ≤ Arithmetic.eval s b <;>
        simp [offset, hxy] <;> omega
  | not a ih =>
    have h := ih (!f) k st
    have he : (if Boolean.eval s a.not = f
        then k else 0) =
        (if Boolean.eval s a = !f
        then k else 0) := by
      cases hb : Boolean.eval s a <;> cases f <;>
        simp [Boolean.eval, hb]
    simp only [Boolean.compile]
    rw [he]
    exact h
  | and a b iha ihb =>
    cases f
    · simp only [Boolean.compile]
      cases ha : Boolean.eval s a
      · exact Correct.run [] (b.compile false k)
          (by simp) (by simp)
          (by simp [Boolean.eval, ha] <;> omega)
          (iha false
            ((b.compile false k).length + k) st)
      · exact Steps.trans
          (Correct.run [] (b.compile false k)
            (by simp) (by simp) rfl
            (iha false
            ((b.compile false k).length + k) st))
          (Correct.run (a.compile false
              ((b.compile false k).length + k)) []
            (by simp) (by simp [ha])
            (by simp [Boolean.eval, ha] <;> omega)
            (ihb false k st))
    · simp only [Boolean.compile]
      cases ha : Boolean.eval s a
      · exact Correct.run [] (b.compile true k)
          (by simp) (by simp)
          (by simp [Boolean.eval, ha] <;> omega)
          (iha false
            (b.compile true k).length st)
      · exact Steps.trans
          (Correct.run [] (b.compile true k)
            (by simp) (by simp) rfl
            (iha false
            (b.compile true k).length st))
          (Correct.run (a.compile false
              (b.compile true k).length) []
            (by simp) (by simp [ha])
            (by simp [Boolean.eval, ha] <;> omega)
            (ihb true k st))

-- Length of B(b, f, k) does
-- not depend on k.
theorem Boolean.compile_length
    (b : Boolean) (f : Bool) (k k' : Int) :
    (b.compile f k).length =
      (b.compile f k').length := by
  induction b generalizing f k k' with
  | tru => cases f <;> simp [Boolean.compile]
  | fal => cases f <;> simp [Boolean.compile]
  | eq a b => cases f <;> simp [Boolean.compile]
  | leq a b => cases f <;> simp [Boolean.compile]
  | not a ih =>
    simp only [Boolean.compile]
    exact ih _ _ _
  | and a b iha ihb =>
    cases f
    · simp only [Boolean.compile, List.length_append]
      have h1 := iha false
        ((b.compile false k).length + k) 0
      have h2 := iha false
        ((b.compile false k').length + k') 0
      have h3 := ihb false k k'
      omega
    · simp only [Boolean.compile, List.length_append]
      have h1 := iha false
        (b.compile true k).length 0
      have h2 := iha false
        (b.compile true k').length 0
      have h3 := ihb true k k'
      omega

-- K(b) = some v means b has
-- value v in every store.
theorem Boolean.const_eval
    (b : Boolean) (v : Bool) (s : State)
    (h : b.const = some v) :
    Boolean.eval s b = v := by
  induction b generalizing v with
  | tru =>
    simp [Boolean.const] at h
    simp [Boolean.eval, h]
  | fal =>
    simp [Boolean.const] at h
    simp [Boolean.eval, h]
  | eq a b => simp [Boolean.const] at h
  | leq a b => simp [Boolean.const] at h
  | not a ih =>
    simp only [Boolean.const] at h
    cases ha : a.const with
    | none => simp [ha] at h
    | some w =>
      rw [ha] at h
      have := ih w ha
      cases w <;> cases v <;> simp_all [Boolean.eval]
  | and a b iha ihb =>
    simp only [Boolean.const] at h
    cases ha : a.const with
    | none =>
      cases hb : b.const with
      | none => simp [ha, hb] at h
      | some w =>
        cases w
        · simp [ha, hb] at h
          subst h
          simp [Boolean.eval, ihb false hb]
        · simp [ha, hb] at h
    | some u =>
      cases u
      · simp [ha] at h
        subst h
        simp [Boolean.eval, iha false ha]
      · cases hb : b.const with
        | none => simp [ha, hb] at h
        | some w =>
          cases w
          · simp [ha, hb] at h
            subst h
            simp [Boolean.eval, ihb false hb]
          · simp [ha, hb] at h
            subst h
            simp [Boolean.eval, iha true ha,
              ihb true hb]

-- 5. Command correctness.

-- The loop code, when K(b₀) is
-- not false.
theorem Command.whil_code
    (r : List Boolean) (b : Boolean) (c : Command)
    (hk : (Boolean.test r b).const ≠ some false) :
    (Command.whil b c).gen r =
      Command.loopCode b (Boolean.test r b)
        (c.gen (Facts.kill r c))
        (c.lastIf (Facts.kill r c)) := by
  cases h : (Boolean.test r b).const with
  | none => simp [Command.gen, h]
  | some v =>
    cases v
    · exact absurd h hk
    · simp [Command.gen, h]

-- The main theorem, for any ρ.
-- If c takes s to s' (Exec)
-- and ρ holds in s, G(ρ, c),
-- from pc 0, ends just past its
-- code with the stack as it
-- was and store s'. L(ρ, c) is
-- correct too (both at once,
-- since each needs the other).
-- Induction on c; loops use
-- Loop.simple / Loop.correct.
theorem Command.gen_both
    (c : Command) :
    ∀ r, c.CodeOK r ∧ c.LastOK r := by
  induction c with
  | skip =>
    intro r
    refine ⟨?_, Command.lastOK_skip r⟩
    intro s s' hr h st
    cases h
    exact Steps.refl _ _
  | assign x a =>
    intro r
    refine ⟨?_, Command.lastOK_assign r x a⟩
    intro s s' hr h st
    cases h
    simp only [Command.gen]
    refine Steps.trans (Correct.run [] [.str x]
      (by simp) (by simp) rfl
      (Arithmetic.compile_correct a st s)) ?_
    refine Correct.one_at a.compile [] (.str x)
      (by simp) (by simp) ?_
    intro hf
    simp only [step, hf]
    simp [offset]
  | seq c1 c2 ih1 ih2 =>
    intro r
    obtain ⟨ih1, ih1L⟩ := ih1 r
    obtain ⟨ih2, ih2L⟩ := ih2 (c1.post r)
    refine ⟨?_, Command.lastOK_seq r c1 c2
      ih1 ih1L ih2 ih2L⟩
    intro s s' hr h st
    cases h with
    | seq _ s1 _ _ _ h1 h2 =>
    simp only [Command.gen]
    refine Steps.trans (Correct.run []
      (c2.gen (c1.post r))
      (by simp) (by simp) rfl (ih1 hr h1 st)) ?_
    exact Correct.run (c1.gen r) []
      (by simp) (by simp) (by simp <;> omega)
      (ih2 (Command.hold_post c1 r hr h1) h2 st)
  | ifte b c1 c2 ih1 ih2 =>
    intro r
    obtain ⟨ih1, -⟩ := ih1 (r ++ b.learn true)
    obtain ⟨ih2, -⟩ := ih2 (r ++ b.learn false)
    refine ⟨?_, Command.lastOK_ifte r b c1 c2
      ih1 ih2⟩
    intro s s' hr h st
    cases hk : (Boolean.test r b).const with
    | some v =>
      have hv := fun s => Boolean.const_eval (Boolean.test r b) v s hk
      cases v
      · simp only [Command.gen, hk]
        cases h with
        | ifTrue _ _ _ _ _ hb h1 =>
          rw [← Boolean.test_eval hr, hv] at hb
          cases hb
        | ifFalse _ _ _ _ _ hb h2 =>
          exact ih2 (Facts.hold_append hr
          (Boolean.learn_hold b false hb)) h2 st
      · simp only [Command.gen, hk]
        cases h with
        | ifTrue _ _ _ _ _ hb h1 =>
          exact ih1 (Facts.hold_append hr
          (Boolean.learn_hold b true hb)) h1 st
        | ifFalse _ _ _ _ _ hb h2 =>
          rw [← Boolean.test_eval hr, hv] at hb
          cases hb
    | none =>
    by_cases hz : (c2.gen (r ++ b.learn false)).length = 0
    · have he : (c2.gen (r ++ b.learn false)) = [] :=
        List.eq_nil_of_length_eq_zero hz
      simp only [Command.gen, hk, hz, ↓reduceIte]
      cases h with
      | ifTrue _ _ _ _ _ hb h1 =>
        have hB := Boolean.compile_correct (Boolean.test r b) false
          (c1.gen (r ++ b.learn true)).length st s
        rw [Boolean.test_eval hr, hb] at hB
        refine Steps.trans (Correct.run []
          (c1.gen (r ++ b.learn true))
          (by simp) (by simp) rfl hB) ?_
        exact Correct.run
          ((Boolean.test r b).compile false (c1.gen (r ++ b.learn true)).length) []
          (by simp) (by simp)
          (by simp <;> omega) (ih1 (Facts.hold_append hr
          (Boolean.learn_hold b true hb)) h1 st)
      | ifFalse _ _ _ _ _ hb h2 =>
        have hB := Boolean.compile_correct (Boolean.test r b) false
          (c1.gen (r ++ b.learn true)).length st s
        rw [Boolean.test_eval hr, hb] at hB
        refine Steps.trans (Correct.run []
          (c1.gen (r ++ b.learn true))
          (by simp) (by simp) rfl hB) ?_
        exact Correct.run
          ((Boolean.test r b).compile false (c1.gen (r ++ b.learn true)).length
            ++ (c1.gen (r ++ b.learn true))) []
          (by simp [he]) (by simp <;> omega)
          (by simp [he] <;> omega) (ih2 (Facts.hold_append hr
          (Boolean.learn_hold b false hb)) h2 st)
    by_cases hz1 : (c1.gen (r ++ b.learn true)).length = 0
    · have he : (c1.gen (r ++ b.learn true)) = [] :=
        List.eq_nil_of_length_eq_zero hz1
      simp only [Command.gen, hk, hz, hz1,
        ↓reduceIte]
      cases h with
      | ifTrue _ _ _ _ _ hb h1 =>
        have hB := Boolean.compile_correct (Boolean.test r b) true
          (c2.gen (r ++ b.learn false)).length st s
        rw [Boolean.test_eval hr, hb] at hB
        refine Steps.trans (Correct.run []
          (c2.gen (r ++ b.learn false))
          (by simp) (by simp) rfl hB) ?_
        exact Correct.run
          ((Boolean.test r b).compile true (c2.gen (r ++ b.learn false)).length
            ++ (c2.gen (r ++ b.learn false))) []
          (by simp [he]) (by simp <;> omega)
          (by simp [he] <;> omega) (ih1 (Facts.hold_append hr
          (Boolean.learn_hold b true hb)) h1 st)
      | ifFalse _ _ _ _ _ hb h2 =>
        have hB := Boolean.compile_correct (Boolean.test r b) true
          (c2.gen (r ++ b.learn false)).length st s
        rw [Boolean.test_eval hr, hb] at hB
        refine Steps.trans (Correct.run []
          (c2.gen (r ++ b.learn false))
          (by simp) (by simp) rfl hB) ?_
        exact Correct.run
          ((Boolean.test r b).compile true (c2.gen (r ++ b.learn false)).length) []
          (by simp) (by simp)
          (by simp <;> omega) (ih2 (Facts.hold_append hr
          (Boolean.learn_hold b false hb)) h2 st)
    · simp only [Command.gen, hk, hz, hz1,
        ↓reduceIte]
      cases h with
      | ifTrue _ _ _ _ _ hb h1 =>
        have hB := Boolean.compile_correct (Boolean.test r b) false
          ((c1.gen (r ++ b.learn true)).length + 1) st s
        rw [Boolean.test_eval hr, hb] at hB
        refine Steps.trans (Correct.run []
          ((c1.gen (r ++ b.learn true)) ++ [.jmp ((c2.gen (r ++ b.learn false)).length + 1)]
            ++ (c2.gen (r ++ b.learn false)))
          (by simp) (by simp) rfl hB) ?_
        refine Steps.trans (Correct.run
          ((Boolean.test r b).compile false ((c1.gen (r ++ b.learn true)).length + 1))
          ([.jmp ((c2.gen (r ++ b.learn false)).length + 1)]
            ++ (c2.gen (r ++ b.learn false)))
          (by simp) (by simp) rfl (ih1 (Facts.hold_append hr
          (Boolean.learn_hold b true hb)) h1 st)) ?_
        refine Correct.one_at
          ((Boolean.test r b).compile false ((c1.gen (r ++ b.learn true)).length + 1)
            ++ (c1.gen (r ++ b.learn true)))
          (c2.gen (r ++ b.learn false)) (.jmp ((c2.gen (r ++ b.learn false)).length + 1))
          (by simp) (by simp; omega) ?_
        intro hf
        simp only [step, hf]
        simp [offset]
        omega
      | ifFalse _ _ _ _ _ hb h2 =>
        have hB := Boolean.compile_correct (Boolean.test r b) false
          ((c1.gen (r ++ b.learn true)).length + 1) st s
        rw [Boolean.test_eval hr, hb] at hB
        refine Steps.trans (Correct.run []
          ((c1.gen (r ++ b.learn true)) ++ [.jmp ((c2.gen (r ++ b.learn false)).length + 1)]
            ++ (c2.gen (r ++ b.learn false)))
          (by simp) (by simp) rfl hB) ?_
        exact Correct.run
          ((Boolean.test r b).compile false ((c1.gen (r ++ b.learn true)).length + 1)
            ++ (c1.gen (r ++ b.learn true))
            ++ [.jmp ((c2.gen (r ++ b.learn false)).length + 1)]) []
          (by simp) (by simp <;> omega)
          (by simp <;> omega) (ih2 (Facts.hold_append hr
          (Boolean.learn_hold b false hb)) h2 st)
  | whil b c ih =>
    intro r
    refine ⟨?_, Command.lastOK_whil r b c⟩
    intro s s' hr h st
    obtain ⟨ih, ihL⟩ := ih (Facts.kill r c)
    by_cases hk : (Boolean.test r b).const = some false
    · have hv := Boolean.const_eval (Boolean.test r b) false s hk
      rw [Boolean.test_eval hr] at hv
      simp only [Command.gen, hk]
      cases h with
      | whileFalse _ _ _ hb =>
        exact Steps.refl _ _
      | whileTrue _ s1 _ _ _ hb h1 h2 =>
        rw [hv] at hb
        cases hb
    rw [Command.whil_code r b c hk]
    have hI := Facts.hold_kill c hr
    have hstep : ∀ {s s1 : State},
        Facts.Hold (Facts.kill r c) s →
        Exec c s s1 →
        Facts.Hold (Facts.kill r c) s1 :=
      fun h1 h2 => Facts.hold_kill_exec h1 h2
    cases hl : c.lastIf (Facts.kill r c) with
    | none =>
      simp only [Command.loopCode]
      exact Loop.simple
        (Boolean.compile_length b true _ 0)
        (fun h1 h2 st => ih h1 h2 st)
        (fun st s => Boolean.compile_correct b true _ st s)
        hstep
        (fun st => by
          rw [← Boolean.test_eval hr b]
          exact Boolean.compile_correct _ false _ st s)
        hI h st
    | some q =>
      obtain ⟨P, e, X, Y⟩ := q
      simp only [Command.loopCode]
      exact Loop.correct
        (Boolean.compile_length b true _ 0)
        (Boolean.compile_length b true _ 0)
        (fun h1 h2 => ihL P e X Y hl h1 h2)
        (fun st s => Boolean.compile_correct e false _ st s)
        (fun st s => Boolean.compile_correct b true _ st s)
        (fun st s => Boolean.compile_correct b true _ st s)
        hstep
        (fun st => by
          rw [← Boolean.test_eval hr b]
          exact Boolean.compile_correct _ false _ st s)
        hI h st

-- Every run of c is a run of
-- c.polish n.
theorem Command.exec_polish : ∀ (n : Nat) {c : Command}
    {s s' : State}, Exec c s s' → Exec (Command.polish n c) s s'
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => by
    simp only [Command.polish]
    exact Command.exec_polish n (Command.exec_opt (Command.exec_tifs
      (Command.exec_opt (Command.exec_sink
      (Command.exec_ra _ (Command.exec_opt (Command.exec_kprop h)))))))

-- The form used by Spec:
-- simplify, close loops, peel,
-- simplify, close loops again,
-- guard equality tests (band),
-- split loops, simplify, close
-- loops, facts, thread ifs
-- (tifs), simplify, peel,
-- simplify, close, tifs,
-- simplify, unroll, simplify,
-- tifs, simplify, propagate
-- constants once more
-- (kprop), simplify, split
-- (for tests the unrolled
-- loops never change),
-- simplify, sink assignments
-- into ifs (sink), simplify,
-- split, simplify, tifs,
-- simplify, 3 rounds of
-- polish, kprop1, simplify,
-- tifs, simplify, then
-- G([], ·), then
-- thread jumps 8 times. A run
-- of c is a run of the
-- polished program, G([], ·)
-- is correct for that
-- (gen_both, no facts hold
-- in every store), and
-- threading keeps a run that
-- ends past the code.
theorem Command.compile_correct
    {c : Command} {s s' : State}
    (h : Exec c s s')
    (st : List Nat) :
    Steps c.compile
      ⟨0, st, s⟩
      ⟨c.compile.length, st, s'⟩ := by
  unfold Command.compile
  rw [Thread.length_iter]
  refine Thread.steps_iter 8 ?_ rfl
  exact ((Command.gen_both
    (Command.polish 3
      c.opt.lil.close.cprop.opt.close.band.split.opt.close.facts.tifs.opt.cprop.opt.close.tifs.opt.unroll.opt.tifs.opt.kprop.opt.split.opt.ra.sink.opt.split.opt.tifs.opt).kprop1.opt.tifs.opt)
    []).1 (by intro f hf; simp at hf)
    (Command.exec_opt <| Command.exec_tifs <| Command.exec_opt <|
      Command.exec_kprop1 <| Command.exec_polish 3 <| Command.exec_opt (Command.exec_tifs
      (Command.exec_opt (Command.exec_split _
      (Command.exec_opt (Command.exec_sink (Command.exec_ra _
      (Command.exec_opt (Command.exec_split _ (Command.exec_opt (Command.exec_kprop
      (Command.exec_opt (Command.exec_tifs (Command.exec_opt (Command.exec_unroll _
      (Command.exec_opt (Command.exec_tifs (Command.exec_close
      (Command.exec_opt (Command.exec_cprop (Command.exec_opt (Command.exec_tifs
      (Command.exec_facts (Command.exec_close
      (Command.exec_opt (Command.exec_split _
        (Command.exec_band (Command.exec_close (Command.exec_opt (Command.exec_cprop
          (Command.exec_close (Command.exec_lil _ (Command.exec_opt h))))))))))))))))))))))))))))))))) st
