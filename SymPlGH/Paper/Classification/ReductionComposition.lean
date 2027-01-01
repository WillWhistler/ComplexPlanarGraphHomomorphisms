module

public import SymPlGH.Paper.Classification.ReductionTransfers
public import SymPlGH.Reduction.StructuredAdaptiveRoundQuery
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived
public import SymPlGH.Complexity.Structured.OptionMapWithRetained
public import SymPlGH.Complexity.Structured.OptionMap
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# A composition of reductions is a reduction (Sections 2.3 and 25)

Let the problem of `P` reduce to that of `Q` by `R₁`, and that of `Q` to that
of `R` by `R₂`. The composed reduction keeps, for every question of `R₁` in
the current round, the state of `R₂` on it: the question and the answers of
`R` so far. One round of `R₂` on such a state is one batch of questions to
`R`, so the composed reduction is an adaptive reduction to the problem that
advances these states, followed by a finite query to `R`. Every round of `R₁`
takes a fixed polynomial number `N` of rounds, in which all its questions are
advanced together; `N` is at least the number of rounds of `R₂` on each of
them, and the states stop changing once `R₂` has finished. Every state also
carries the answers of `R₁`'s earlier rounds and a round counter, so the next
round is computed from the last batch of states alone.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open PlanarHom.Complexity (numberFieldEncoding)

variable {q n m : ℕ} {P : Presentation q} {Q : Presentation n} {R : Presentation m}

/-- The structured words of answer histories. -/
abbrev historyBits (F : ExactFieldPresentation) :=
  listBitEncoding (listBitEncoding (fieldBits F))

/-- A state of the composed reduction: a state of the second reduction (a
question and the answers so far), the answers of the earlier rounds of the
first reduction, and the round counter. -/
abbrev ComposedState (Q : Presentation n) (R : Presentation m) :=
  (PlaneGraphInput × List (List R.field.K)) × (List (List Q.field.K) × ℕ)

abbrev composedStateBits (Q : Presentation n) (R : Presentation m) :
    SymPlGH.BitEncoding (ComposedState Q R) :=
  prodBitEncoding (historyPairBits R.field) (prodBitEncoding (historyBits Q.field) natBitEncoding)

section Composition

variable (R₁ : GraphReduction P Q) (R₂ : GraphReduction Q R)

/-- One round of the second reduction on a state; the counter goes up by one. -/
def composedStep (e : ComposedState Q R) : ComposedState Q R :=
  (R₂.toStructured.advance e.1, (e.2.1, e.2.2 + 1))

/-- **One round on a state is a finite query to `R`.** -/
def composedStepQuery :
    StructuredFiniteQuery (composedStateBits Q R) publicInputBits.toFinEncoding
      (composedStateBits Q R) (fieldBits R.field) (composedStep R₂) (value R) where
  queries e := R₂.toStructured.roundFiniteQuery.queries e.1
  recover e answers := (R₂.toStructured.roundFiniteQuery.recover e.1 answers, (e.2.1, e.2.2 + 1))
  correct e := by
    simp only [composedStep]
    rw [R₂.toStructured.roundFiniteQuery.correct e.1]
  queryProgram := R₂.toStructured.roundFiniteQuery.queryProgram.comp
    (projectFirst (historyPairBits R.field) (prodBitEncoding (historyBits Q.field) natBitEncoding))
  queryProgram_run e := by
    simp only [Program.comp_run, projectFirst_run]
    exact R₂.toStructured.roundFiniteQuery.queryProgram_run e.1
  recoveryProgram := by
    let E := composedStateBits Q R
    let A := listBitEncoding (fieldBits R.field)
    let S := historyPairBits R.field
    let Rest := prodBitEncoding (historyBits Q.field) natBitEncoding
    let old := projectFirst E A
    let answers := projectSecond E A
    let state := (projectFirst S Rest).comp old
    let first := R₂.toStructured.roundFiniteQuery.recoveryProgram.comp (state.fanout answers)
    let rest := (projectSecond S Rest).comp old
    let earlier := (projectFirst (historyBits Q.field) natBitEncoding).comp rest
    let counter := (projectSecond (historyBits Q.field) natBitEncoding).comp rest
    let next := add.comp (counter.fanout (constant (prodBitEncoding E A) natBitEncoding 1))
    exact first.fanout (earlier.fanout next)
  recoveryProgram_run input := by
    rcases input with ⟨⟨s, d, j⟩, answers⟩
    simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      constant_run, add_run]
    rw [R₂.toStructured.roundFiniteQuery.recoveryProgram_run]

/-- A bound on the question batches of the first reduction. -/
def firstQueryBound : Polynomial ℕ := Classical.choose R₁.toStructured.queryBitBound

theorem firstQueryBound_spec : ∀ input rounds,
    rounds < R₁.roundPolynomial.eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) →
    (optionBitEncoding (listBitEncoding publicInputBits.toFinEncoding)).size
      (R₁.structuredNext (input, SymPlGH.Reduction.Exact.adaptiveAnswerTrace
        R₁.structuredNext (value Q) input rounds)) ≤
      (firstQueryBound R₁).eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) :=
  Classical.choose_spec R₁.toStructured.queryBitBound

/-- The number of rounds of the composed reduction for one round of the first. -/
def stepsPolynomial : Polynomial ℕ := R₂.roundPolynomial.comp (firstQueryBound R₁) + 1

def steps (input : PlaneGraphInput) : ℕ :=
  (stepsPolynomial R₁ R₂).eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input)

/-- The batch that starts a round of the first reduction: a fixed state first,
then one fresh state for every question. -/
def launchBatch (earlier : List (List Q.field.K)) (queries : List PlaneGraphInput) :
    List (ComposedState Q R) :=
  ((fallbackPlaneGraph, []), (earlier, 0)) :: queries.map fun query => ((query, []), (earlier, 0))

def launch (input : PlaneGraphInput) (earlier : List (List Q.field.K)) :
    Option (List (ComposedState Q R)) :=
  (R₁.structuredNext (input, earlier)).map (launchBatch earlier)

/-- The answers of the first reduction recorded in a batch of states. -/
def recordedAnswers : List (ComposedState Q R) → List (List Q.field.K)
  | [] => []
  | e :: rest => e.2.1 ++ [rest.map fun e => R₂.recover e.1]

/-- A batch is finished once its counter has reached `steps`. -/
def finished (input : PlaneGraphInput) : List (ComposedState Q R) → Bool
  | [] => true
  | e :: _ => decide (steps R₁ R₂ input ≤ e.2.2)

def lastBatch (history : List (List (ComposedState Q R))) : List (ComposedState Q R) :=
  history.reverse[0]?.getD []

def composedNext (pair : PlaneGraphInput × List (List (ComposedState Q R))) :
    Option (List (ComposedState Q R)) :=
  if finished R₁ R₂ pair.1 (lastBatch pair.2) then
    launch R₁ pair.1 (recordedAnswers R₂ (lastBatch pair.2))
  else some (lastBatch pair.2)

def composedRecover (pair : PlaneGraphInput × List (List (ComposedState Q R))) : P.field.K :=
  R₁.recover (pair.1, recordedAnswers R₂ (lastBatch pair.2))

/-! ### The programs of the composed reduction -/

/-- The structured words of composed histories and of their pairs with a graph. -/
abbrev composedHistoryBits (Q : Presentation n) (R : Presentation m) :=
  listBitEncoding (listBitEncoding (composedStateBits Q R))

abbrev composedPairBits (Q : Presentation n) (R : Presentation m) :=
  prodBitEncoding publicInputBits.toFinEncoding (composedHistoryBits Q R)

def defaultState : ComposedState Q R := ((fallbackPlaneGraph, []), ([], 0))

def lastBatchProgram :
    Program (List (List (ComposedState Q R))) (List (ComposedState Q R))
      (composedHistoryBits Q R) (listBitEncoding (composedStateBits Q R)) :=
  (optionGetD (listBitEncoding (composedStateBits Q R)) []).comp
    ((selectOptionalFramedList (listBitEncoding (composedStateBits Q R))).comp
      ((constant (composedHistoryBits Q R) natBitEncoding 0).fanout
        (reverseFramedList (listBitEncoding (composedStateBits Q R)))))

theorem lastBatchProgram_run (history : List (List (ComposedState Q R))) :
    (lastBatchProgram (Q := Q) (R := R)).run history = lastBatch history := by
  simp [lastBatchProgram, lastBatch, Program.comp_run, Program.fanout_run,
    selectOptionalFramedList_run, reverseFramedList_run, optionGetD_run]

def stepsProgram : Program PlaneGraphInput ℕ publicInputBits.toFinEncoding natBitEncoding :=
  unaryToBinary.comp ((fixedNaturalPolynomialEval (stepsPolynomial R₁ R₂)).comp
    (physicalEncodingSizeUnary publicInputBits.toFinEncoding))

theorem stepsProgram_run (input : PlaneGraphInput) :
    (stepsProgram R₁ R₂).run input = steps R₁ R₂ input := by
  simp [stepsProgram, steps, Program.comp_run]

section Programs

local notation "E" => composedStateBits Q R
local notation "PE" => composedPairBits Q R
local notation "HQ" => historyBits Q.field
local notation "SR" => historyPairBits R.field
local notation "RestB" => prodBitEncoding (historyBits Q.field) natBitEncoding

def batchProgram :
    Program (PlaneGraphInput × List (List (ComposedState Q R))) (List (ComposedState Q R))
      PE (listBitEncoding E) :=
  (lastBatchProgram (Q := Q) (R := R)).comp
    (projectSecond publicInputBits.toFinEncoding (composedHistoryBits Q R))

def headProgram :
    Program (PlaneGraphInput × List (List (ComposedState Q R))) (Option (ComposedState Q R))
      PE (optionBitEncoding E) :=
  (selectOptionalFramedList E).comp ((constant PE natBitEncoding 0).fanout batchProgram)

def finishedProgram :
    Program (PlaneGraphInput × List (List (ComposedState Q R))) Bool PE boolBitEncoding := by
  let present := (optionIsSome E).comp headProgram
  let counter := (optionGetD natBitEncoding 0).comp
    ((mapOptionProgram ((projectSecond HQ natBitEncoding).comp (projectSecond SR RestB))
      defaultState).comp headProgram)
  let early := lessThan.comp (counter.fanout
    ((stepsProgram R₁ R₂).comp (projectFirst publicInputBits.toFinEncoding (composedHistoryBits Q R))))
  let late := (selectByBool boolBitEncoding).comp
    (early.fanout ((constant PE boolBitEncoding false).fanout (constant PE boolBitEncoding true)))
  exact (selectByBool boolBitEncoding).comp (present.fanout (late.fanout
    (constant PE boolBitEncoding true)))

theorem finishedProgram_run (pair : PlaneGraphInput × List (List (ComposedState Q R))) :
    (finishedProgram R₁ R₂).run pair = finished R₁ R₂ pair.1 (lastBatch pair.2) := by
  simp only [finishedProgram, headProgram, batchProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, constant_run, lastBatchProgram_run,
    selectOptionalFramedList_run, optionIsSome_run, mapOptionProgram_run, optionGetD_run,
    lessThan_run, stepsProgram_run, selectByBool_run]
  rcases lastBatch pair.2 with _ | ⟨e, rest⟩
  · simp [finished]
  · by_cases h : e.2.2 < steps R₁ R₂ pair.1
    · simp [finished, h]
    · simp [finished, h, not_lt.mp h]

def recordedProgram :
    Program (PlaneGraphInput × List (List (ComposedState Q R))) (List (List Q.field.K))
      PE HQ := by
  let erased := (selectEraseFramedList E).comp ((constant PE natBitEncoding 0).fanout batchProgram)
  let first := (projectFirst (optionBitEncoding E) (listBitEncoding E)).comp erased
  let rest := (projectSecond (optionBitEncoding E) (listBitEncoding E)).comp erased
  let earlier := (optionGetD HQ []).comp
    ((mapOptionProgram ((projectFirst HQ natBitEncoding).comp (projectSecond SR RestB))
      defaultState).comp first)
  let answers := (mapFramedList (R₂.recoveryProgram.comp (projectFirst SR RestB))).comp rest
  let appended := (appendSingletonFramedList (listBitEncoding (fieldBits Q.field))).comp
    (earlier.fanout answers)
  exact (selectByBool HQ).comp (((optionIsSome E).comp first).fanout
    (appended.fanout (constant PE HQ [])))

theorem recordedProgram_run (pair : PlaneGraphInput × List (List (ComposedState Q R))) :
    (recordedProgram R₂).run pair = recordedAnswers R₂ (lastBatch pair.2) := by
  simp only [recordedProgram, batchProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, constant_run, lastBatchProgram_run,
    selectEraseFramedList_run, optionIsSome_run, mapOptionProgram_run, optionGetD_run,
    mapFramedList_run, selectByBool_run, appendSingletonFramedList_run]
  rcases lastBatch pair.2 with _ | ⟨e, rest⟩
  · simp [recordedAnswers]
  · simp [recordedAnswers, GraphReduction.recoveryProgram_run]

def launchClient :
    Program (List PlaneGraphInput × List (List Q.field.K)) (List (ComposedState Q R))
      (prodBitEncoding (listBitEncoding publicInputBits.toFinEncoding) HQ)
      (listBitEncoding E) := by
  let I := publicInputBits.toFinEncoding
  let Hist := listBitEncoding (listBitEncoding (fieldBits R.field))
  let IQ := prodBitEncoding I HQ
  let fresh : Program (PlaneGraphInput × List (List Q.field.K)) (ComposedState Q R) IQ E :=
    ((projectFirst I HQ).fanout (constant IQ Hist [])).fanout
      ((projectSecond I HQ).fanout (constant IQ natBitEncoding 0))
  let Input := prodBitEncoding (listBitEncoding I) HQ
  let fixed : Program (List PlaneGraphInput × List (List Q.field.K)) (ComposedState Q R)
      Input E :=
    ((constant Input I fallbackPlaneGraph).fanout (constant Input Hist [])).fanout
      ((projectSecond (listBitEncoding I) HQ).fanout (constant Input natBitEncoding 0))
  exact (consFramedList E).comp (fixed.fanout
    ((mapFramedList fresh).comp (attachRetainedToFramedList I HQ)))

theorem launchClient_run (queries : List PlaneGraphInput) (earlier : List (List Q.field.K)) :
    (launchClient (Q := Q) (R := R)).run (queries, earlier) = launchBatch earlier queries := by
  simp [launchClient, launchBatch, Program.comp_run, Program.fanout_run, mapFramedList_run,
    attachRetainedToFramedList_run, consFramedList_run]

def composedNextProgram :
    Program (PlaneGraphInput × List (List (ComposedState Q R))) (Option (List (ComposedState Q R)))
      PE (optionBitEncoding (listBitEncoding E)) := by
  let I := publicInputBits.toFinEncoding
  let recorded := recordedProgram R₂
  let asked := R₁.structuredNextProgram.comp
    ((projectFirst I (composedHistoryBits Q R)).fanout recorded)
  let paired := (mapOptionWithRetained (launchClient (Q := Q) (R := R)) []).comp
    (asked.fanout recorded)
  let launched := (mapOptionProgram
    (projectSecond (listBitEncoding I) (listBitEncoding E)) ([], [])).comp paired
  let again := (optionSome (listBitEncoding E)).comp batchProgram
  exact (selectByBool (optionBitEncoding (listBitEncoding E))).comp
    ((finishedProgram R₁ R₂).fanout (launched.fanout again))

theorem composedNextProgram_run (pair : PlaneGraphInput × List (List (ComposedState Q R))) :
    (composedNextProgram R₁ R₂).run pair = composedNext R₁ R₂ pair := by
  simp only [composedNextProgram, batchProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, lastBatchProgram_run, finishedProgram_run,
    recordedProgram_run, GraphReduction.structuredNextProgram_run, mapOptionWithRetained_run,
    mapOptionProgram_run, optionSome_run, selectByBool_run, composedNext, launch]
  split_ifs
  · cases R₁.structuredNext (pair.1, recordedAnswers R₂ (lastBatch pair.2)) <;>
      simp [launchClient_run]
  · rfl

def composedRecoverProgram :
    Program (PlaneGraphInput × List (List (ComposedState Q R))) P.field.K PE (fieldBits P.field) :=
  R₁.recoveryProgram.comp
    ((projectFirst publicInputBits.toFinEncoding (composedHistoryBits Q R)).fanout
      (recordedProgram R₂))

theorem composedRecoverProgram_run (pair : PlaneGraphInput × List (List (ComposedState Q R))) :
    (composedRecoverProgram R₁ R₂).run pair = composedRecover R₁ R₂ pair := by
  simp only [composedRecoverProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    recordedProgram_run, GraphReduction.recoveryProgram_run, composedRecover]

end Programs

/-! ### The composed history -/

section Semantics

theorem trace_stop {Input Query Answer : Type}
    (next : Input × List (List Answer) → Option (List Query)) (oracle : Query → Answer)
    (input : Input) (k : ℕ) (h : next (input, adaptiveAnswerTrace next oracle input k) = none) :
    ∀ j, adaptiveAnswerTrace next oracle input (k + j) = adaptiveAnswerTrace next oracle input k := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have hstep : adaptiveAnswerTrace next oracle input (k + j + 1) =
        match next (input, adaptiveAnswerTrace next oracle input (k + j)) with
        | none => adaptiveAnswerTrace next oracle input (k + j)
        | some queries => adaptiveAnswerTrace next oracle input (k + j) ++
            [queries.map oracle] := rfl
    rw [← Nat.add_assoc, hstep, ih, h]

theorem trace_some {Input Query Answer : Type}
    (next : Input × List (List Answer) → Option (List Query)) (oracle : Query → Answer)
    (input : Input) (k : ℕ) {queries : List Query}
    (h : next (input, adaptiveAnswerTrace next oracle input k) = some queries) :
    adaptiveAnswerTrace next oracle input (k + 1) =
      adaptiveAnswerTrace next oracle input k ++ [queries.map oracle] := by
  have hstep : adaptiveAnswerTrace next oracle input (k + 1) =
      match next (input, adaptiveAnswerTrace next oracle input k) with
      | none => adaptiveAnswerTrace next oracle input k
      | some queries => adaptiveAnswerTrace next oracle input k ++ [queries.map oracle] := rfl
  rw [hstep, h]

/-- The batch of a round of the first reduction after `j` rounds of the
second. -/
def advancedBatch (earlier : List (List Q.field.K)) (queries : List PlaneGraphInput) (j : ℕ) :
    List (ComposedState Q R) :=
  ((R₂.toStructured.advance^[j] (fallbackPlaneGraph, []), (earlier, j))) ::
    queries.map fun query => (R₂.toStructured.advance^[j] (query, []), (earlier, j))

theorem launchBatch_eq (earlier : List (List Q.field.K)) (queries : List PlaneGraphInput) :
    launchBatch earlier queries = advancedBatch R₂ earlier queries 0 := by
  simp [launchBatch, advancedBatch]

theorem advancedBatch_step (earlier : List (List Q.field.K)) (queries : List PlaneGraphInput)
    (j : ℕ) :
    (advancedBatch R₂ earlier queries j).map (composedStep R₂) =
      advancedBatch R₂ earlier queries (j + 1) := by
  simp [advancedBatch, composedStep, Function.iterate_succ_apply']

theorem lastBatch_append (history : List (List (ComposedState Q R)))
    (batch : List (ComposedState Q R)) : lastBatch (history ++ [batch]) = batch := by
  simp [lastBatch]

theorem finished_advancedBatch (input : PlaneGraphInput) (earlier : List (List Q.field.K))
    (queries : List PlaneGraphInput) (j : ℕ) :
    finished R₁ R₂ input (advancedBatch R₂ earlier queries j) =
      decide (steps R₁ R₂ input ≤ j) := rfl

/-- The second reduction has finished on a question after its rounds. -/
theorem recover_advance (query : PlaneGraphInput) (j : ℕ) (hj : R₂.roundCount query ≤ j) :
    R₂.recover (R₂.toStructured.advance^[j] (query, [])) = value Q query := by
  rw [StructuredAdaptiveFiniteQuery.advance_iterate]
  change R₂.recover (query, adaptiveAnswerTrace R₂.structuredNext (value R) query j) = _
  rw [GraphReduction.structuredNext, cappedTrace_eq, min_eq_right hj, ← answerTrace_eq_exact]
  exact R₂.correct query

theorem recordedAnswers_advancedBatch (earlier : List (List Q.field.K))
    (queries : List PlaneGraphInput) (j : ℕ) (hj : ∀ query ∈ queries, R₂.roundCount query ≤ j) :
    recordedAnswers R₂ (advancedBatch R₂ earlier queries j) =
      earlier ++ [queries.map (value Q)] := by
  simp only [advancedBatch, recordedAnswers, List.map_map]
  congr 2
  exact List.map_congr_left fun query hq => recover_advance R₂ query j (hj query hq)

theorem roundCount_le_steps (input : PlaneGraphInput) (k : ℕ)
    (hk : k < R₁.roundPolynomial.eval
      (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input))
    {queries : List PlaneGraphInput}
    (h : R₁.structuredNext (input, adaptiveAnswerTrace R₁.structuredNext (value Q) input k) =
      some queries) :
    ∀ query ∈ queries, R₂.roundCount query < steps R₁ R₂ input := by
  intro query hq
  have hbound := firstQueryBound_spec R₁ input k hk
  rw [h, optionBitEncoding_size_some] at hbound
  have helem := elementSize_le_listBitEncodingSize publicInputBits.toFinEncoding hq
  have hsize : SymPlGH.BitEncoding.size publicInputBits.toFinEncoding query ≤
      (firstQueryBound R₁).eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) := by
    omega
  have h1 := R₂.roundCount_le query
  have h2 : R₂.roundPolynomial.eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding query) ≤
      R₂.roundPolynomial.eval ((firstQueryBound R₁).eval
        (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input)) :=
    polynomial_eval_mono R₂.roundPolynomial hsize
  simp only [steps, stepsPolynomial, Polynomial.eval_add, Polynomial.eval_comp,
    Polynomial.eval_one]
  omega

local notation "T₁" input => SymPlGH.Reduction.Exact.adaptiveAnswerTrace R₁.structuredNext (value Q) input
local notation "Tc" input =>
  SymPlGH.Reduction.Exact.adaptiveAnswerTrace (composedNext R₁ R₂) (composedStep R₂) input

theorem steps_pos (input : PlaneGraphInput) : 0 < steps R₁ R₂ input := by
  simp [steps, stepsPolynomial]

/-- **Within a round of the first reduction**, the last batch holds the states
of its questions after `j` rounds of the second reduction. -/
theorem composed_within (input : PlaneGraphInput) (i : ℕ)
    (hfin : finished R₁ R₂ input (lastBatch ((Tc input) (i * steps R₁ R₂ input))) = true)
    (hrec : recordedAnswers R₂ (lastBatch ((Tc input) (i * steps R₁ R₂ input))) = (T₁ input) i)
    {queries : List PlaneGraphInput}
    (hq : R₁.structuredNext (input, (T₁ input) i) = some queries) :
    ∀ j, 1 ≤ j → j ≤ steps R₁ R₂ input →
      lastBatch ((Tc input) (i * steps R₁ R₂ input + j)) =
        advancedBatch R₂ ((T₁ input) i) queries j := by
  set N := steps R₁ R₂ input with hN
  have hlaunch : composedNext R₁ R₂ (input, (Tc input) (i * N)) =
      some (launchBatch ((T₁ input) i) queries) := by
    simp only [composedNext, hfin, ite_true, hrec, launch, hq]
    rfl
  intro j hj1 hjN
  induction j with
  | zero => omega
  | succ j ihj =>
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      rw [trace_some _ _ _ _ hlaunch, lastBatch_append, launchBatch_eq, advancedBatch_step]
    · have hprev := ihj hj0 (by omega)
      have hsome : composedNext R₁ R₂ (input, (Tc input) (i * N + j)) =
          some (advancedBatch R₂ ((T₁ input) i) queries j) := by
        simp only [composedNext, hprev, finished_advancedBatch]
        rw [ite_eq_right_iff.mpr (by intro h; simp at h; omega)]
      rw [← Nat.add_assoc, trace_some _ _ _ _ hsome, lastBatch_append, advancedBatch_step]

theorem launch_none (input : PlaneGraphInput) (i : ℕ)
    (hfin : finished R₁ R₂ input (lastBatch ((Tc input) (i * steps R₁ R₂ input))) = true)
    (hrec : recordedAnswers R₂ (lastBatch ((Tc input) (i * steps R₁ R₂ input))) = (T₁ input) i)
    (hq : R₁.structuredNext (input, (T₁ input) i) = none) :
    composedNext R₁ R₂ (input, (Tc input) (i * steps R₁ R₂ input)) = none := by
  simp only [composedNext, hfin, ite_true, hrec, launch, hq]
  rfl

/-- **The composed history at the end of a round of the first reduction.** -/
theorem composed_round (input : PlaneGraphInput) (i : ℕ)
    (hi : i ≤ R₁.roundPolynomial.eval
      (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input)) :
    finished R₁ R₂ input (lastBatch ((Tc input) (i * steps R₁ R₂ input))) = true ∧
      recordedAnswers R₂ (lastBatch ((Tc input) (i * steps R₁ R₂ input))) = (T₁ input) i := by
  induction i with
  | zero => simp [lastBatch, finished, recordedAnswers, SymPlGH.Reduction.Exact.adaptiveAnswerTrace]
  | succ i ih =>
    obtain ⟨hfin, hrec⟩ := ih (by omega)
    set N := steps R₁ R₂ input with hN
    rcases hq : R₁.structuredNext (input, (T₁ input) i) with _ | queries
    · have hnone := launch_none R₁ R₂ input i hfin hrec hq
      have hstop := trace_stop (composedNext R₁ R₂) (composedStep R₂) input (i * N) hnone N
      have hT : (T₁ input) (i + 1) = (T₁ input) i := by
        have := trace_stop R₁.structuredNext (value Q) input i hq 1
        simpa using this
      rw [show (i + 1) * N = i * N + N by ring, hstop, hT]
      exact ⟨hfin, hrec⟩
    · have hcount := roundCount_le_steps R₁ R₂ input i (by omega) hq
      have hlast := composed_within R₁ R₂ input i hfin hrec hq N (steps_pos R₁ R₂ input) le_rfl
      rw [show (i + 1) * N = i * N + N by ring, hlast, finished_advancedBatch,
        recordedAnswers_advancedBatch R₂ _ _ _ (fun query hq' => (hcount query hq').le),
        trace_some _ _ _ _ hq]
      simp [hN]

/-- The batches that the composed reduction asks. -/
def AskedBatch (input : PlaneGraphInput) (batch : List (ComposedState Q R)) : Prop :=
  ∃ i j queries, i < R₁.roundPolynomial.eval
      (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) ∧
    j < steps R₁ R₂ input ∧ R₁.structuredNext (input, (T₁ input) i) = some queries ∧
    batch = advancedBatch R₂ ((T₁ input) i) queries j

/-- The batches of the composed history. -/
def HistoryBatch (input : PlaneGraphInput) (batch : List (ComposedState Q R)) : Prop :=
  ∃ i j queries, i < R₁.roundPolynomial.eval
      (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) ∧
    j ≤ steps R₁ R₂ input ∧ R₁.structuredNext (input, (T₁ input) i) = some queries ∧
    batch = advancedBatch R₂ ((T₁ input) i) queries j

theorem composed_asked (input : PlaneGraphInput) (k : ℕ)
    (hk : k < R₁.roundPolynomial.eval
      (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) * steps R₁ R₂ input) :
    composedNext R₁ R₂ (input, (Tc input) k) = none ∨
      ∃ batch, composedNext R₁ R₂ (input, (Tc input) k) = some batch ∧
        AskedBatch R₁ R₂ input batch := by
  set N := steps R₁ R₂ input with hN
  have hNpos : 0 < N := steps_pos R₁ R₂ input
  have hdecomp : k = (k / N) * N + k % N := by
    have := Nat.div_add_mod k N
    rw [Nat.mul_comm] at this
    omega
  have hmod : k % N < N := Nat.mod_lt _ hNpos
  have hi : k / N < R₁.roundPolynomial.eval
      (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) := by
    rw [Nat.div_lt_iff_lt_mul hNpos]
    exact hk
  obtain ⟨hfin, hrec⟩ := composed_round R₁ R₂ input (k / N) hi.le
  rw [← hN] at hfin hrec
  rw [hdecomp]
  rcases hq : R₁.structuredNext (input, (T₁ input) (k / N)) with _ | queries
  · left
    have hnone := launch_none R₁ R₂ input (k / N) hfin hrec hq
    rw [trace_stop _ _ _ _ hnone (k % N)]
    exact hnone
  · right
    rcases Nat.eq_zero_or_pos (k % N) with h0 | h0
    · rw [h0, Nat.add_zero]
      refine ⟨launchBatch ((T₁ input) (k / N)) queries, ?_, k / N, 0, queries, hi, hNpos, hq,
        launchBatch_eq R₂ _ _⟩
      simp only [composedNext, hfin, ite_true, hrec, launch, hq]
      rfl
    · have hlast := composed_within R₁ R₂ input (k / N) hfin hrec hq (k % N) h0 hmod.le
      rw [← hN] at hlast
      refine ⟨advancedBatch R₂ ((T₁ input) (k / N)) queries (k % N), ?_, k / N, k % N, queries,
        hi, hmod, hq, rfl⟩
      simp only [composedNext, hlast, finished_advancedBatch]
      rw [ite_eq_right_iff.mpr (by intro h; simp at h; omega)]

theorem composed_history (input : PlaneGraphInput) (k : ℕ)
    (hk : k ≤ R₁.roundPolynomial.eval
      (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) * steps R₁ R₂ input) :
    ∀ batch ∈ (Tc input) k, HistoryBatch R₁ R₂ input batch := by
  induction k with
  | zero => simp [SymPlGH.Reduction.Exact.adaptiveAnswerTrace]
  | succ k ih =>
    have hprev := ih (by omega)
    rcases composed_asked R₁ R₂ input k (by omega) with h | ⟨batch, h, i, j, queries, hi, hj, hq, hb⟩
    · rw [show k + 1 = k + 0 + 1 from rfl]
      have := trace_stop _ _ _ _ h 1
      rw [this]
      exact hprev
    · rw [trace_some _ _ _ _ h]
      intro b hbmem
      rcases List.mem_append.mp hbmem with hmem | hmem
      · exact hprev b hmem
      · rw [List.mem_singleton] at hmem
        rw [hmem, hb, advancedBatch_step]
        exact ⟨i, j + 1, queries, hi, hj, hq, rfl⟩

/-! ### Size bounds -/

def secondResponseBound : Polynomial ℕ := Classical.choose R₂.toStructured.responseBitBound

def firstResponseBound : Polynomial ℕ := Classical.choose R₁.toStructured.responseBitBound

theorem secondHistory_size (query : PlaneGraphInput) (j : ℕ) :
    (historyBits R.field).size
        (SymPlGH.Reduction.Exact.adaptiveAnswerTrace R₂.structuredNext (value R) query j) ≤
      (secondResponseBound R₂).eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding query) := by
  have hc := R₂.roundCount_le query
  have heq : SymPlGH.Reduction.Exact.adaptiveAnswerTrace R₂.structuredNext (value R) query j =
      SymPlGH.Reduction.Exact.adaptiveAnswerTrace R₂.structuredNext (value R) query
        (min j (R₂.roundPolynomial.eval
          (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding query))) := by
    rw [GraphReduction.structuredNext, cappedTrace_eq, cappedTrace_eq]
    congr 1
    omega
  rw [heq]
  exact Classical.choose_spec R₂.toStructured.responseBitBound query _ (min_le_right _ _)

theorem firstHistory_size (input : PlaneGraphInput) (i : ℕ)
    (hi : i ≤ R₁.roundPolynomial.eval
      (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input)) :
    (historyBits Q.field).size ((T₁ input) i) ≤
      (firstResponseBound R₁).eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) :=
  Classical.choose_spec R₁.toStructured.responseBitBound input i hi

/-- A bound on the questions, the fixed one included. -/
def questionBound : Polynomial ℕ :=
  firstQueryBound R₁ + Polynomial.C (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding
    fallbackPlaneGraph)

/-- A bound on the states. -/
def stateBound : Polynomial ℕ :=
  2 * (2 * questionBound R₁ + 1 + (secondResponseBound R₂).comp (questionBound R₁)) + 1 +
    (2 * firstResponseBound R₁ + 1 + (stepsPolynomial R₁ R₂ + 1))

/-- A bound on the batches. -/
def batchBound : Polynomial ℕ :=
  2 * ((1 + firstQueryBound R₁) * (stateBound R₁ R₂ + 1) + 1)

theorem natBitEncoding_size_le_self (j : ℕ) : natBitEncoding.size j ≤ j := by
  rw [natBitEncoding_size_eq_natSize]
  exact Nat.size_le.mpr (Nat.lt_two_pow_self)

theorem state_size (input : PlaneGraphInput) (i j : ℕ) (query : PlaneGraphInput)
    (hi : i ≤ R₁.roundPolynomial.eval
      (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input))
    (hj : j ≤ steps R₁ R₂ input)
    (hquery : SymPlGH.BitEncoding.size publicInputBits.toFinEncoding query ≤
      (questionBound R₁).eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input)) :
    (composedStateBits Q R).size
        (R₂.toStructured.advance^[j] (query, []), ((T₁ input) i, j)) ≤
      (stateBound R₁ R₂).eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) := by
  rw [StructuredAdaptiveFiniteQuery.advance_iterate]
  have h2 := secondHistory_size R₂ query j
  have h2' : (secondResponseBound R₂).eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding query) ≤
      (secondResponseBound R₂).eval ((questionBound R₁).eval
        (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input)) :=
    polynomial_eval_mono _ hquery
  have h1 := firstHistory_size R₁ input i hi
  have hn := natBitEncoding_size_le_self j
  have hs : steps R₁ R₂ input = (stepsPolynomial R₁ R₂).eval
      (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) := rfl
  simp only [prodBitEncoding_size, stateBound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp]
  change 2 * (2 * _ + 1 + (historyBits R.field).size
      (SymPlGH.Reduction.Exact.adaptiveAnswerTrace R₂.structuredNext (value R) query j)) + 1 +
    (2 * (historyBits Q.field).size ((T₁ input) i) + 1 + natBitEncoding.size j) ≤ _
  omega

theorem historyBatch_size (input : PlaneGraphInput) (batch : List (ComposedState Q R))
    (h : HistoryBatch R₁ R₂ input batch) :
    (listBitEncoding (composedStateBits Q R)).size batch ≤
      (batchBound R₁ R₂).eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) := by
  obtain ⟨i, j, queries, hi, hj, hq, rfl⟩ := h
  set sx := SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input with hsx
  have hbatch := firstQueryBound_spec R₁ input i hi
  rw [hq, optionBitEncoding_size_some, ← hsx] at hbatch
  have hquery : ∀ query ∈ queries, SymPlGH.BitEncoding.size publicInputBits.toFinEncoding query ≤
      (questionBound R₁).eval sx := by
    intro query hmem
    have := elementSize_le_listBitEncodingSize publicInputBits.toFinEncoding hmem
    simp only [questionBound, Polynomial.eval_add, Polynomial.eval_C]
    omega
  have hfixed : SymPlGH.BitEncoding.size publicInputBits.toFinEncoding fallbackPlaneGraph ≤
      (questionBound R₁).eval sx := by
    simp [questionBound]
  have hlen : queries.length ≤ (firstQueryBound R₁).eval sx := by
    have := length_le_listBitEncodingSize publicInputBits.toFinEncoding queries
    omega
  have hsize := listBitEncoding_size_le (composedStateBits Q R)
    (advancedBatch R₂ ((T₁ input) i) queries j) ((stateBound R₁ R₂).eval sx) (by
      intro e he
      simp only [advancedBatch, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨query, hmem, rfl⟩
      · exact state_size R₁ R₂ input i j _ hi.le hj hfixed
      · exact state_size R₁ R₂ input i j _ hi.le hj (hquery query hmem))
  have hlen' : (advancedBatch R₂ ((T₁ input) i) queries j).length ≤
      1 + (firstQueryBound R₁).eval sx := by
    simp only [advancedBatch, List.length_cons, List.length_map]
    omega
  calc _ ≤ 2 * ((advancedBatch R₂ ((T₁ input) i) queries j).length *
        ((stateBound R₁ R₂).eval sx + 1) + 1) := hsize
    _ ≤ 2 * ((1 + (firstQueryBound R₁).eval sx) * ((stateBound R₁ R₂).eval sx + 1) + 1) := by
      gcongr
    _ = _ := by
      simp only [batchBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one]

theorem composed_queryBitBound : ∃ bound : Polynomial ℕ, ∀ input rounds,
    rounds < (R₁.roundPolynomial * stepsPolynomial R₁ R₂).eval
      (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) →
    (optionBitEncoding (listBitEncoding (composedStateBits Q R))).size
      (composedNext R₁ R₂ (input, (Tc input) rounds)) ≤
      bound.eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) := by
  refine ⟨batchBound R₁ R₂ + 1, fun input k hk => ?_⟩
  rw [Polynomial.eval_mul] at hk
  rcases composed_asked R₁ R₂ input k hk with h | ⟨batch, h, i, j, queries, hi, hj, hq, hb⟩
  · rw [h, optionBitEncoding_size_none]
    simp
  · rw [h, optionBitEncoding_size_some]
    have := historyBatch_size R₁ R₂ input batch ⟨i, j, queries, hi, hj.le, hq, hb⟩
    simp only [Polynomial.eval_add, Polynomial.eval_one]
    omega

theorem composed_responseBitBound : ∃ bound : Polynomial ℕ, ∀ input rounds,
    rounds ≤ (R₁.roundPolynomial * stepsPolynomial R₁ R₂).eval
      (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) →
    (composedHistoryBits Q R).size ((Tc input) rounds) ≤
      bound.eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) := by
  refine ⟨2 * ((R₁.roundPolynomial * stepsPolynomial R₁ R₂) * (batchBound R₁ R₂ + 1) + 1),
    fun input k hk => ?_⟩
  set sx := SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input
  rw [Polynomial.eval_mul] at hk
  have hsize := listBitEncoding_size_le (listBitEncoding (composedStateBits Q R)) ((Tc input) k)
    ((batchBound R₁ R₂).eval sx)
    (fun batch hb => historyBatch_size R₁ R₂ input batch (composed_history R₁ R₂ input k hk batch hb))
  have hlen := trace_length_le (composedNext R₁ R₂) (composedStep R₂) input k
  calc _ ≤ 2 * (((Tc input) k).length * ((batchBound R₁ R₂).eval sx + 1) + 1) := hsize
    _ ≤ 2 * ((R₁.roundPolynomial.eval sx * steps R₁ R₂ input) *
        ((batchBound R₁ R₂).eval sx + 1) + 1) := by
      gcongr
      exact hlen.trans hk
    _ = _ := by
      simp only [steps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      rfl

end Semantics

/-- **The composed reduction**, to the problem that advances the states. -/
def composedStructured :
    StructuredAdaptiveFiniteQuery publicInputBits.toFinEncoding (composedStateBits Q R)
      (fieldBits P.field) (composedStateBits Q R) (value P) (composedStep R₂) where
  toAdaptiveFiniteQuery := {
    next := composedNext R₁ R₂
    recover := composedRecover R₁ R₂
    rounds := fun input => (R₁.roundPolynomial * stepsPolynomial R₁ R₂).eval
      (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input)
    correct := by
      intro input
      rw [Polynomial.eval_mul]
      obtain ⟨-, hrec⟩ := composed_round R₁ R₂ input
        (R₁.roundPolynomial.eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input))
        le_rfl
      simp only [composedRecover]
      change R₁.recover (input, recordedAnswers R₂ (lastBatch
        (SymPlGH.Reduction.Exact.adaptiveAnswerTrace (composedNext R₁ R₂) (composedStep R₂) input
          (R₁.roundPolynomial.eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) *
            steps R₁ R₂ input)))) = _
      rw [hrec]
      exact R₁.toStructured.correct input }
  roundPolynomial := R₁.roundPolynomial * stepsPolynomial R₁ R₂
  rounds_eq := fun _ => rfl
  nextProgram := composedNextProgram R₁ R₂
  nextProgram_run := composedNextProgram_run R₁ R₂
  recoveryProgram := composedRecoverProgram R₁ R₂
  recoveryProgram_run := composedRecoverProgram_run R₁ R₂
  queryBitBound := composed_queryBitBound R₁ R₂
  responseBitBound := composed_responseBitBound R₁ R₂

/-- **The composition of two reductions**, as a structured adaptive reduction. -/
def composedReduction :
    StructuredAdaptiveFiniteQuery publicInputBits.toFinEncoding publicInputBits.toFinEncoding
      (fieldBits P.field) (fieldBits R.field) (value P) (value R) :=
  (composedStructured R₁ R₂).compOfOracleOutputSize (composedStepQuery R₂) fallbackPlaneGraph
    (ghFieldValue_polynomialOutputSize R)

end Composition

end SymPlGH.Classification

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

variable {q n m : ℕ} {P : Presentation q} {Q : Presentation n} {R : Presentation m}

theorem size_eq_three_mul (input : PlaneGraphInput) :
    SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input =
      (Polynomial.C 3 * Polynomial.X).eval (encodePlaneGraphInput input).length := by
  rw [publicInputBits_size]
  simp

/-- **A structured adaptive reduction between graph problems is a reduction.** -/
def toGraphReduction
    (S : StructuredAdaptiveFiniteQuery publicInputBits.toFinEncoding publicInputBits.toFinEncoding
      (fieldBits P.field) (fieldBits R.field) (value P) (value R)) : GraphReduction P R where
  next := S.next
  recover := S.recover
  roundPolynomial := S.roundPolynomial.comp (Polynomial.C 3 * Polynomial.X)
  nextPolynomialTime := by
    have h1 := TM2OutputSize.comp_polytime_witnesses (historyPair_parse_polytime R.field)
      S.nextProgram.polytime
    have h2 := TM2OutputSize.comp_polytime_witnesses h1 structuredGHOption_to_public_polytime
    refine tm2_congr h2 id (fun _ => rfl) (fun p => ?_)
    change _ = encodeOption (encodeList encodePlaneGraphInput) (S.nextProgram.run p)
    rw [S.nextProgram_run]
  recoveryPolynomialTime := by
    have h1 := TM2OutputSize.comp_polytime_witnesses (historyPair_parse_polytime R.field)
      S.recoveryProgram.polytime
    have h2 := TM2OutputSize.comp_polytime_witnesses h1 P.field.planar_hom_answer_writer
    refine tm2_congr h2 id (fun _ => rfl) (fun p => ?_)
    change _ = encodeValue P.field (S.recoveryProgram.run p)
    rw [S.recoveryProgram_run]
  queryLengthBound := by
    obtain ⟨bound, hbound⟩ := S.queryBitBound
    refine ⟨bound.comp (Polynomial.C 3 * Polynomial.X), fun input round hround => ?_⟩
    rw [Polynomial.eval_comp, ← size_eq_three_mul] at hround ⊢
    rw [answerTrace_eq_exact]
    exact (ghNextWord_length_le_framedSize _).trans (hbound input round hround)
  responseLengthBound := by
    obtain ⟨bound, hbound⟩ := S.responseBitBound
    obtain ⟨c, e, hc⟩ := (ghFieldHistoryToPublic R.field).outputSize
    refine ⟨Polynomial.C c * (bound.comp (Polynomial.C 3 * Polynomial.X) + 1) ^ e,
      fun input round hround => ?_⟩
    rw [Polynomial.eval_comp, ← size_eq_three_mul] at hround
    rw [answerTrace_eq_exact]
    set batches := SymPlGH.Reduction.Exact.adaptiveAnswerTrace S.next (value R) input round
    have hword := ghAnswerWord_length_le_framedSize R.field batches
    have hpub := hc batches
    simp only [ghFieldHistoryToPublic_run] at hpub
    have hstr := hbound input round hround
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_comp]
    calc _ ≤ _ := hword
      _ ≤ _ := hpub
      _ ≤ _ := by
        gcongr
        have hs := publicInputBits_size input
        simp only [Polynomial.eval_X]
        rw [← hs]
        exact hstr
  correct := by
    intro input
    rw [answerTrace_eq_exact, Polynomial.eval_comp, ← size_eq_three_mul, ← S.rounds_eq]
    exact S.correct input

/-- **A composition of reductions is a reduction** (Section 25, and the
reductions of Section 2.3). If the problem of `P` reduces to that of `Q` and
the problem of `Q` reduces to that of `R`, then the problem of `P` reduces to
that of `R`. -/
theorem Reduces.trans (first : Reduces P Q) (second : Reduces Q R) : Reduces P R := by
  obtain ⟨R₁⟩ := first
  obtain ⟨R₂⟩ := second
  exact ⟨toGraphReduction (composedReduction R₁ R₂)⟩

end SymPlGH.Classification
