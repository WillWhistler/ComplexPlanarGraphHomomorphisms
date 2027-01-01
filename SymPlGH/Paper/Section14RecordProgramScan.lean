module

public import SymPlGH.Paper.Section14RecordProgramPieces

/-!
# The states of a fold, one after each prefix, by a machine (proof of Lemma 14.21)

A fold over a list read off the input, whose step never makes the state larger than the larger of the state and a
fixed bound, is computed by one machine with all its intermediate states (`prefixStatesP`): the state after each
prefix of the list, the empty prefix first and the whole list last (`prefixStatesP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run)

section Scan

variable {J S E : Type} {eJ : BitEncoding J} {eS : BitEncoding S} {eE : BitEncoding E}

/-- The state of the scan: the current state and the states before it. -/
abbrev scanBits (eS : BitEncoding S) : BitEncoding (S × List S) := prodBitEncoding eS (listBitEncoding eS)

/-- One step of the scan. -/
def scanStepP (step : Program (S × E) S (prodBitEncoding eS eE) eS) :
    Program ((S × List S) × E) (S × List S) (prodBitEncoding (scanBits eS) eE) (scanBits eS) :=
  let cur : Program ((S × List S) × E) S _ eS := (projectFirst eS _).comp (projectFirst (scanBits eS) eE)
  let acc : Program ((S × List S) × E) (List S) _ (listBitEncoding eS) :=
    (projectSecond eS _).comp (projectFirst (scanBits eS) eE)
  (step.comp (cur.fanout (projectSecond (scanBits eS) eE))).fanout (appP acc (singleProgram cur))

theorem stateAfter_scanStep (step : Program (S × E) S (prodBitEncoding eS eE) eS) :
    ∀ (l : List E) (s : S) (acc : List S), stateAfter (scanStepP step).run (s, acc) l =
      (stateAfter step.run s l, acc ++ (List.range l.length).map fun k => stateAfter step.run s (l.take k))
  | [], s, acc => by simp
  | e :: l, s, acc => by
      rw [stateAfter, List.foldl_cons]
      have hs : (scanStepP step).run ((s, acc), e) = (step.run (s, e), acc ++ [s]) := by simp [scanStepP]
      have := stateAfter_scanStep step l (step.run (s, e)) (acc ++ [s])
      rw [stateAfter] at this
      rw [hs, this]
      refine Prod.ext rfl ?_
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.take_zero, stateAfter_nil,
        List.map_map, List.append_assoc, List.singleton_append]
      exact congrArg (fun t => acc ++ s :: t) (List.map_congr_left fun k _ => rfl)

/-- The size of every state of a fold whose step keeps the state within the larger of it and `c`. -/
theorem stateAfter_size_le (step : Program (S × E) S (prodBitEncoding eS eE) eS) (c : ℕ)
    (hstep : ∀ s e, eS.size (step.run (s, e)) ≤ max (eS.size s) c) :
    ∀ (l : List E) (s : S), eS.size (stateAfter step.run s l) ≤ max (eS.size s) c
  | [], s => le_max_left _ _
  | e :: l, s => by
      have := stateAfter_size_le step c hstep l (step.run (s, e))
      have h2 := hstep s e
      simp only [stateAfter, List.foldl_cons] at this ⊢
      exact this.trans (max_le h2 (le_max_right _ _))

variable (L : Program J (List E) eJ (listBitEncoding eE)) (s₀ : Program J S eJ eS)
  (step : Program (S × E) S (prodBitEncoding eS eE) eS) (c : ℕ) (reset : S)

/-- The constant of the budget of the scan. -/
def scanConst : ℕ := 2 * (L.outputSize.choose + 2) * (s₀.outputSize.choose + c + 2)

/-- The exponent of the budget of the scan. -/
def scanExp : ℕ := L.outputSize.choose_spec.choose + s₀.outputSize.choose_spec.choose

/-- **The states of a fold after each prefix of a list read off the input.** -/
def prefixStatesP : Program J (List S) eJ (listBitEncoding eS) :=
  let fold := (cappedThreadFold (scanBits eS) eE (scanStepP step) (reset, [])).comp
    (((physicalMonomialBudget eJ (scanConst L s₀ c) (scanExp L s₀)).fanout (s₀.fanout (constant eJ _ []))).fanout L)
  appP ((projectSecond eS _).comp ((projectSecond unaryNatBitEncoding (scanBits eS)).comp fold))
    (singleProgram ((projectFirst eS _).comp ((projectSecond unaryNatBitEncoding (scanBits eS)).comp fold)))

theorem prefixStatesP_run (hstep : ∀ s e, eS.size (step.run (s, e)) ≤ max (eS.size s) c) (j : J) :
    (prefixStatesP L s₀ step c reset).run j =
      (List.range ((L.run j).length + 1)).map fun k => stateAfter step.run (s₀.run j) ((L.run j).take k) := by
  set a₁ := L.outputSize.choose
  set b₁ := L.outputSize.choose_spec.choose
  set a₂ := s₀.outputSize.choose
  set b₂ := s₀.outputSize.choose_spec.choose
  set X := eJ.size j + 1
  have hL : (listBitEncoding eE).size (L.run j) ≤ a₁ * X ^ b₁ := L.outputSize.choose_spec.choose_spec j
  have hs : eS.size (s₀.run j) ≤ a₂ * X ^ b₂ := s₀.outputSize.choose_spec.choose_spec j
  have hX : 1 ≤ X := Nat.le_add_left _ _
  set M := max (eS.size (s₀.run j)) c
  have hlen : (L.run j).length ≤ a₁ * X ^ b₁ := (length_le_listBitEncodingSize eE (L.run j)).trans hL
  have hM : M + 2 ≤ (a₂ + c + 2) * X ^ b₂ := by
    have h1 : 1 ≤ X ^ b₂ := Nat.one_le_pow _ _ hX
    have : (a₂ + c + 2) * X ^ b₂ = a₂ * X ^ b₂ + (c + 2) * X ^ b₂ := by ring
    have : c + 2 ≤ (c + 2) * X ^ b₂ := Nat.le_mul_of_pos_right _ h1
    omega
  have hcap : ∀ n, n ≤ (L.run j).length → 2 * (n + 2) * (M + 2) ≤ scanConst L s₀ c * (eJ.size j + 1) ^ scanExp L s₀ := by
    intro n hn
    have h1 : n + 2 ≤ (a₁ + 2) * X ^ b₁ := by
      have : 1 ≤ X ^ b₁ := Nat.one_le_pow _ _ hX
      have : (a₁ + 2) * X ^ b₁ = a₁ * X ^ b₁ + 2 * X ^ b₁ := by ring
      omega
    calc 2 * (n + 2) * (M + 2) ≤ 2 * ((a₁ + 2) * X ^ b₁) * ((a₂ + c + 2) * X ^ b₂) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hM
      _ = scanConst L s₀ c * X ^ scanExp L s₀ := by
          simp only [scanConst, scanExp]; rw [pow_add]; ring
  have hprefix : ∀ consumed remaining, L.run j = consumed ++ remaining →
      (scanBits eS).size (stateAfter (scanStepP step).run (s₀.run j, []) consumed) ≤
        scanConst L s₀ c * (eJ.size j + 1) ^ scanExp L s₀ := by
    intro consumed remaining h
    have hcl : consumed.length ≤ (L.run j).length := by rw [h]; simp
    rw [stateAfter_scanStep]
    have hcur := stateAfter_size_le step c hstep consumed (s₀.run j)
    have hl := listBitEncoding_size_le eS
      ([] ++ (List.range consumed.length).map fun k => stateAfter step.run (s₀.run j) (consumed.take k)) M
      fun v hv => by
        simp only [List.nil_append, List.mem_map, List.mem_range] at hv
        obtain ⟨k, -, rfl⟩ := hv
        exact stateAfter_size_le step c hstep _ _
    simp only [List.nil_append, List.length_map, List.length_range] at hl
    rw [prodBitEncoding_size]
    have := hcap consumed.length hcl
    have e2 : 2 * (consumed.length + 2) * (M + 2) = 2 * (consumed.length * (M + 1) + 1) + 2 * M + 1 +
        (2 * consumed.length + 3 + 2 * M + 2) := by ring
    simp only [List.nil_append] at hl ⊢
    omega
  have e : (prefixStatesP L s₀ step c reset).run j =
      ((cappedThreadFold (scanBits eS) eE (scanStepP step) (reset, [])).run
        (((physicalMonomialBudget eJ (scanConst L s₀ c) (scanExp L s₀)).run j, (s₀.run j, [])), L.run j)).2.2 ++
      [((cappedThreadFold (scanBits eS) eE (scanStepP step) (reset, [])).run
        (((physicalMonomialBudget eJ (scanConst L s₀ c) (scanExp L s₀)).run j, (s₀.run j, [])), L.run j)).2.1] := rfl
  rw [e, physicalMonomialBudget_run, cappedThreadFold_run_of_prefixBound _ _ _ _ _ _ _ hprefix]
  simp only [foldWords_eq_stateAfter]
  rw [stateAfter_scanStep]
  simp only [List.nil_append, List.range_succ, List.map_append, List.map_singleton, List.take_length]

end Scan

end SymPlGH.Paper.Section14Record
