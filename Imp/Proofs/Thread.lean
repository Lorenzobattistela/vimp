import Imp.Machine.Semantics
import Imp.Compiler.Thread

-- Jump threading keeps every run
-- that ends past the last
-- instruction.

open MachineInstruction

theorem Thread.length_pass (p : List MachineInstruction) :
    (Thread.pass p).length = p.length := by
  simp [Thread.pass]

theorem Thread.fetch_pass (p : List MachineInstruction) (i : Int) :
    fetch i (Thread.pass p) = (fetch i p).map (Thread.ins p i.toNat) := by
  unfold fetch
  split
  · rfl
  · simp [Thread.pass, List.getElem?_mapIdx]

-- step only looks at the
-- instruction at pc.
theorem Thread.step_congr {p q : List MachineInstruction} {c : Config}
    (h : fetch c.pc p = fetch c.pc q) : step p c = step q c := by
  unfold step
  rw [h]

theorem Thread.fetch_lt {p : List MachineInstruction} {i : Int}
    {x : MachineInstruction} (h : fetch i p = some x) :
    0 ≤ i ∧ i < p.length := by
  unfold fetch at h
  split at h
  · cases h
  · rename_i hn
    have := (List.getElem?_eq_some_iff.mp h).1
    omega

-- A jmp that is a target stays.
theorem Thread.keep {p : List MachineInstruction} {j k2 : Int}
    (h : Thread.tgt p j = some k2) :
    fetch j (Thread.pass p) = some (jmp k2) := by
  unfold Thread.tgt at h
  split at h
  · rename_i k hj
    have h0 := (Thread.fetch_lt hj).1
    split at h
    · cases h
    · rename_i hn
      simp only [Option.some.injEq] at h
      subst h
      rw [Thread.fetch_pass, hj]
      simp only [Option.map_some, Thread.ins, Option.some.injEq,
        jmp.injEq]
      unfold Thread.off
      have e : ((j.toNat : Int) + k) = j + k := by omega
      have hnone : Thread.tgt p (j + k) = none := by
        unfold Thread.tgt
        split
        · rename_i k3 hk3
          exact absurd hk3 (hn k3)
        · rfl
      rw [e, hnone]
  · cases h

-- One step of the threaded
-- code: the same step, or the
-- step and the jmp it lands on.
theorem Thread.step_pass {p : List MachineInstruction} {c c1 : Config}
    {x : MachineInstruction} (hf : fetch c.pc p = some x)
    (hs : step p c = some c1) :
    step (Thread.pass p) c = some c1 ∨
    ∃ k2, Thread.tgt p c1.pc = some k2 ∧
      step (Thread.pass p) c = some { c1 with pc := c1.pc + k2 } := by
  have h0 := (Thread.fetch_lt hf).1
  have hf' := Thread.fetch_pass p c.pc
  rw [hf] at hf'
  simp only [Option.map_some] at hf'
  rcases c with ⟨pc, st, σ⟩
  simp only at hf hf' h0
  have e : ((pc.toNat : Int)) = pc := by omega
  cases x with
  | jmp k =>
    simp only [Thread.ins, Thread.off, e] at hf'
    split at hf'
    · rename_i k2 ht
      right
      refine ⟨k2, ?_, ?_⟩
      · unfold step at hs
        simp only [hf] at hs
        simp only [Option.some.injEq] at hs
        subst hs
        simpa [offset] using ht
      · unfold step at hs ⊢
        simp only [hf] at hs
        simp only [hf']
        simp only [Option.some.injEq] at hs ⊢
        subst hs
        simp [offset]
        omega
    · left
      rw [Thread.step_congr (q := p) (by simpa [hf] using hf'), hs]
  | jeq k =>
    simp only [Thread.ins, Thread.off, e] at hf'
    split at hf'
    · rename_i k2 ht
      unfold step at hs
      simp only [hf] at hs
      rcases st with _ | ⟨y, _ | ⟨x, st⟩⟩
      · simp at hs
      · simp at hs
      · simp only [Option.some.injEq] at hs
        subst hs
        by_cases hxy : x = y
        · right
          refine ⟨k2, by simpa [hxy, offset] using ht, ?_⟩
          unfold step
          simp only [hf']
          simp [hxy, offset]
          omega
        · left
          unfold step
          simp only [hf']
          simp [hxy]
    · left
      rw [Thread.step_congr (q := p) (by simpa [hf] using hf'), hs]
  | jne k =>
    simp only [Thread.ins, Thread.off, e] at hf'
    split at hf'
    · rename_i k2 ht
      unfold step at hs
      simp only [hf] at hs
      rcases st with _ | ⟨y, _ | ⟨x, st⟩⟩
      · simp at hs
      · simp at hs
      · simp only [Option.some.injEq] at hs
        subst hs
        by_cases hxy : x ≠ y
        · right
          refine ⟨k2, by simpa [hxy, offset] using ht, ?_⟩
          unfold step
          simp only [hf']
          simp [hxy, offset]
          omega
        · left
          unfold step
          simp only [hf']
          simp [hxy]
    · left
      rw [Thread.step_congr (q := p) (by simpa [hf] using hf'), hs]
  | jle k =>
    simp only [Thread.ins, Thread.off, e] at hf'
    split at hf'
    · rename_i k2 ht
      unfold step at hs
      simp only [hf] at hs
      rcases st with _ | ⟨y, _ | ⟨x, st⟩⟩
      · simp at hs
      · simp at hs
      · simp only [Option.some.injEq] at hs
        subst hs
        by_cases hxy : x ≤ y
        · right
          refine ⟨k2, by simpa [hxy, offset] using ht, ?_⟩
          unfold step
          simp only [hf']
          simp [hxy, offset]
          omega
        · left
          unfold step
          simp only [hf']
          simp [hxy]
    · left
      rw [Thread.step_congr (q := p) (by simpa [hf] using hf'), hs]
  | jgt k =>
    simp only [Thread.ins, Thread.off, e] at hf'
    split at hf'
    · rename_i k2 ht
      unfold step at hs
      simp only [hf] at hs
      rcases st with _ | ⟨y, _ | ⟨x, st⟩⟩
      · simp at hs
      · simp at hs
      · simp only [Option.some.injEq] at hs
        subst hs
        by_cases hxy : x > y
        · right
          refine ⟨k2, by simpa [hxy, offset] using ht, ?_⟩
          unfold step
          simp only [hf']
          simp [hxy, offset]
          omega
        · left
          unfold step
          simp only [hf']
          simp [hxy]
    · left
      rw [Thread.step_congr (q := p) (by simpa [hf] using hf'), hs]
  | ldn n =>
    left
    rw [Thread.step_congr (q := p) (by simpa [hf, Thread.ins] using hf'), hs]
  | ldv v =>
    left
    rw [Thread.step_congr (q := p) (by simpa [hf, Thread.ins] using hf'), hs]
  | str v =>
    left
    rw [Thread.step_congr (q := p) (by simpa [hf, Thread.ins] using hf'), hs]
  | add =>
    left
    rw [Thread.step_congr (q := p) (by simpa [hf, Thread.ins] using hf'), hs]
  | sub =>
    left
    rw [Thread.step_congr (q := p) (by simpa [hf, Thread.ins] using hf'), hs]
  | mul =>
    left
    rw [Thread.step_congr (q := p) (by simpa [hf, Thread.ins] using hf'), hs]

-- A run to the end of the code
-- is a run of the threaded
-- code.
theorem Thread.steps_pass {p : List MachineInstruction} {c c' : Config}
    (h : Steps p c c') (he : c'.pc = p.length) :
    Steps (Thread.pass p) c c' := by
  induction h with
  | refl => exact Steps.refl _ _
  | step c c1 c2 hs _ ih =>
    have ih := ih he
    cases hf : fetch c.pc p with
    | none =>
      unfold step at hs
      simp [hf] at hs
    | some x =>
      rcases Thread.step_pass hf hs with h1 | ⟨k2, ht, h2⟩
      · exact Steps.step _ _ _ _ h1 ih
      · have hk := Thread.keep ht
        cases ih with
        | refl =>
          have := (Thread.fetch_lt hk).2
          rw [Thread.length_pass] at this
          omega
        | step _ c3 _ hs3 rest =>
          unfold step at hs3
          simp only [hk, Option.some.injEq] at hs3
          subst hs3
          exact Steps.step _ _ _ _ h2 rest

theorem Thread.length_iter : ∀ (n : Nat) (p : List MachineInstruction),
    (Thread.iter n p).length = p.length
  | 0, _ => rfl
  | n + 1, p => by
    simp only [Thread.iter]
    rw [Thread.length_iter n, Thread.length_pass]

-- n passes keep the run too.
theorem Thread.steps_iter : ∀ (n : Nat) {p : List MachineInstruction}
    {c c' : Config}, Steps p c c' → c'.pc = p.length →
    Steps (Thread.iter n p) c c'
  | 0, _, _, _, h, _ => h
  | n + 1, p, _, _, h, he => by
    simp only [Thread.iter]
    exact Thread.steps_iter n (Thread.steps_pass h he)
      (by rw [Thread.length_pass]; exact he)
