module

public import SymPlGH.Paper.Classification.B3Reduces
public import SymPlGH.Reduction.AdaptiveEvaluator
public import SymPlGH.Reduction.StructuredAdaptivePromiseBridge
public import SymPlGH.Problem.AdaptivePublicToStructured
public import SymPlGH.Problem.AdaptiveStructuredInputWriter
public import SymPlGH.Problem.ExactPublicPromiseAccess
public import SymPlGH.Problem.ReplayGuardedAdaptiveReduction
public import SymPlGH.Problem.Graph.GraphCodeGrammar
public import SymPlGH.Problem.EdgeScaleAlgorithm
public import SymPlGH.Problem.TruthTableAdaptiveEmbedding
public import SymPlGH.Bridge.EncodedRecoveryProgram
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.PhysicalEncodingSize
public import SymPlGH.Complexity.Structured.FixedNaturalPolynomialEval
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.NaturalDivision

/-!
# The transfers of a reduction (Section 2.3)

A reduction of a first problem to a second computes the first in polynomial
time with an oracle for the second. Its two transfers: membership in FP
passes from the second problem to the first, and `#P`-hardness from the first
to the second. Between two problems that reduce to each other both properties
pass in both directions.

A reduction (`Reduces`) is read as a structured adaptive reduction with the
same oracle calls. Its round count is a polynomial in the length of the public
graph word, while the structured interface counts rounds in the length of the
binary graph word; the next round is therefore cut off once the history has as
many batches as the reduction has rounds, which leaves the answer history
unchanged from that round on. An algorithm for the oracle is then substituted
into the structured reduction, and a hardness reduction to the first problem
is composed with it as a promised oracle reduction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open PlanarHom.Complexity (numberFieldEncoding PromisePolyTimeTuringReduction countingProblem)

/-! ### Answer histories -/

theorem answerTrace_eq_exact {Input Query Answer : Type}
    (next : Input × List (List Answer) → Option (List Query))
    (oracle : Query → Answer) (input : Input) (rounds : ℕ) :
    answerTrace next oracle input rounds =
      SymPlGH.Reduction.Exact.adaptiveAnswerTrace next oracle input rounds := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
    simp only [answerTrace, SymPlGH.Reduction.Exact.adaptiveAnswerTrace, ih]
    cases next (input, SymPlGH.Reduction.Exact.adaptiveAnswerTrace next oracle input rounds) <;>
      rfl

/-- The next round, cut off once the history has `cap input` batches. -/
def cappedNext {Input Query Answer : Type}
    (next : Input × List (List Answer) → Option (List Query)) (cap : Input → ℕ)
    (pair : Input × List (List Answer)) : Option (List Query) :=
  if pair.2.length < cap pair.1 then next pair else none

section Trace

variable {Input Query Answer : Type}
  (next : Input × List (List Answer) → Option (List Query))
  (oracle : Query → Answer) (input : Input)

local notation "T" => SymPlGH.Reduction.Exact.adaptiveAnswerTrace

theorem trace_length_or_stop (k : ℕ) :
    (T next oracle input k).length = k ∨ next (input, T next oracle input k) = none := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    have hstep : T next oracle input (k + 1) =
        match next (input, T next oracle input k) with
        | none => T next oracle input k
        | some queries => T next oracle input k ++ [queries.map oracle] := rfl
    rcases hnext : next (input, T next oracle input k) with _ | queries
    · right
      rw [hstep, hnext]
      exact hnext
    · left
      rw [hstep, hnext]
      rcases ih with ih | ih
      · simp [ih]
      · rw [hnext] at ih
        exact absurd ih (by simp)

theorem trace_length_le (k : ℕ) : (T next oracle input k).length ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep : T next oracle input (k + 1) =
        match next (input, T next oracle input k) with
        | none => T next oracle input k
        | some queries => T next oracle input k ++ [queries.map oracle] := rfl
    rcases hnext : next (input, T next oracle input k) with _ | queries
    · rw [hstep, hnext]
      show (T next oracle input k).length ≤ k + 1
      omega
    · rw [hstep, hnext]
      show (T next oracle input k ++ [queries.map oracle]).length ≤ k + 1
      simp only [List.length_append, List.length_singleton]
      omega

/-- The history of the cut-off rounds is the history at the cut. -/
theorem cappedTrace_eq (cap : Input → ℕ) (k : ℕ) :
    T (cappedNext next cap) oracle input k = T next oracle input (min k (cap input)) := by
  induction k with
  | zero => simp [SymPlGH.Reduction.Exact.adaptiveAnswerTrace]
  | succ k ih =>
    have hstep : T (cappedNext next cap) oracle input (k + 1) =
        match cappedNext next cap (input, T (cappedNext next cap) oracle input k) with
        | none => T (cappedNext next cap) oracle input k
        | some queries => T (cappedNext next cap) oracle input k ++ [queries.map oracle] :=
      rfl
    rw [hstep, ih]
    by_cases hk : k < cap input
    · have hmin : min k (cap input) = k := min_eq_left hk.le
      have hmin' : min (k + 1) (cap input) = k + 1 := min_eq_left hk
      rw [hmin, hmin']
      have hlen := trace_length_le next oracle input k
      have hcap : cappedNext next cap (input, T next oracle input k) =
          next (input, T next oracle input k) := by
        simp only [cappedNext]
        simp [lt_of_le_of_lt hlen hk]
      rw [hcap]
      rfl
    · have hmin : min k (cap input) = cap input := min_eq_right (not_lt.mp hk)
      have hmin' : min (k + 1) (cap input) = cap input := min_eq_right (by omega)
      rw [hmin, hmin']
      have hnone : cappedNext next cap (input, T next oracle input (cap input)) = none := by
        simp only [cappedNext]
        split_ifs with hlt
        · rcases trace_length_or_stop next oracle input (cap input) with h | h
          · simp only [h] at hlt
            exact absurd hlt (lt_irrefl _)
          · exact h
        · rfl
      rw [hnone]

end Trace

/-! ### Public and structured words of a graph with an answer history -/

private noncomputable def answerBatchWriter (F : ExactFieldPresentation) :
    Program (List F.K) (List F.K)
      (listBitEncoding (valueBitEncoding F.toValueCodecPresentation))
      (bitizedEncoding
        (SymPlGH.Statement.encodeList
          (SymPlGH.Statement.encodeValue F.toValueCodecPresentation))
        (SymPlGH.Statement.encodeValueList_injective F.toValueCodecPresentation)) := by
  let V := F.toValueCodecPresentation
  let word := SymPlGH.Statement.encodeList (SymPlGH.Statement.encodeValue V)
  have hraw := framed_list_to_statement_polynomial_time
    (valueBitEncoding V) (SymPlGH.Statement.encodeValue V) (fun _ => rfl)
  have hbit := TM2OutputSize.comp_polytime_witnesses hraw
    ⟨AlphabetMachine.bitizeOutputWitness word
      (SymPlGH.Statement.encodeValueList_injective V)⟩
  exact Program.ofPolytime _ _ (id ∘ id) (by exact hbit)

private noncomputable def answerHistoryWriter (F : ExactFieldPresentation) :
    Program (List (List F.K)) (List (List F.K))
      (listBitEncoding (listBitEncoding (valueBitEncoding F.toValueCodecPresentation)))
      (bitizedEncoding
        (SymPlGH.Statement.encodeList (SymPlGH.Statement.encodeList
          (SymPlGH.Statement.encodeValue F.toValueCodecPresentation)))
        (encodeAdaptiveAnswerTrace_injective F.toValueCodecPresentation)) := by
  let V := F.toValueCodecPresentation
  let batchWord := SymPlGH.Statement.encodeList (SymPlGH.Statement.encodeValue V)
  let batchBits := bitizedEncoding batchWord (SymPlGH.Statement.encodeValueList_injective V)
  let nestedWord := SymPlGH.Statement.encodeList batchWord
  have hraw := framed_list_to_statement_polynomial_time batchBits batchWord (fun _ => rfl)
  have hbit := TM2OutputSize.comp_polytime_witnesses hraw
    ⟨AlphabetMachine.bitizeOutputWitness nestedWord (encodeAdaptiveAnswerTrace_injective V)⟩
  let outer : Program (List (List F.K)) (List (List F.K)) (listBitEncoding batchBits)
      (bitizedEncoding nestedWord (encodeAdaptiveAnswerTrace_injective V)) :=
    Program.ofPolytime _ _ (id ∘ id) (by exact hbit)
  exact outer.comp (mapFramedList (answerBatchWriter F))

private theorem answerHistoryWriter_run (F : ExactFieldPresentation)
    (batches : List (List F.K)) : (answerHistoryWriter F).run batches = batches := by
  change batches.map (fun batch => (answerBatchWriter F).run batch) = batches
  have h : ∀ batch, (answerBatchWriter F).run batch = batch := fun _ => rfl
  simp [h]

/-- **Writing a reduction input.** A polynomial-time standard TM2 writes the
structured pair of a plane graph and an answer history as the public pair
word. -/
theorem historyPair_write_polytime (F : ExactFieldPresentation) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (historyPairBits F).encode
      (encodePair encodePlaneGraphInput (encodeList (encodeList (encodeValue F))))
      (id : PlaneGraphInput × List (List F.K) → PlaneGraphInput × List (List F.K))) := by
  let V := F.toValueCodecPresentation
  have hval : SymPlGH.Statement.encodeValue V = encodeValue F :=
    funext F.toValueCodecPresentation_encodeValue
  let history := (answerHistoryWriter F).comp (ghFieldHistoryToPublic F)
  let step := history.mapSecond publicInputBits.toFinEncoding
  have hpair := public_pair_to_statement_polynomial_time encodePlaneGraphInput
    (SymPlGH.Statement.encodeList (SymPlGH.Statement.encodeValue V))
    encodePlaneGraphInput_injective (encodeAdaptiveAnswerTrace_injective V)
  have h := TM2OutputSize.comp_polytime_witnesses step.polytime hpair
  refine tm2_congr h id (fun _ => rfl) (fun p => ?_)
  rcases p with ⟨g, batches⟩
  have hrun : step.run (g, batches) = (g, batches) := by
    change (g, (answerHistoryWriter F).run ((ghFieldHistoryToPublic F).run batches)) = _
    rw [ghFieldHistoryToPublic_run, answerHistoryWriter_run]
  change _ = SymPlGH.Statement.encodePair encodePlaneGraphInput
    (SymPlGH.Statement.encodeList (SymPlGH.Statement.encodeList
      (SymPlGH.Statement.encodeValue V))) (id (step.run (g, batches)))
  rw [hrun, hval]
  rfl

theorem encodePair_length {α β : Type} (ea : α → List Alphabet) (eb : β → List Alphabet)
    (pair : α × β) :
    (encodePair ea eb pair).length = (ea pair.1).length + (eb pair.2).length + 3 := by
  simp only [encodePair, List.length_append, List.length_singleton]
  omega

/-! ### A reduction as a structured adaptive reduction -/

variable {q n : ℕ} {P : Presentation q} {Q : Presentation n}

/-- The type of the reductions behind `Reduces P Q`. -/
abbrev GraphReduction (P : Presentation q) (Q : Presentation n) :=
  OracleReduction encodePlaneGraphInput (encodeValue P.field) encodePlaneGraphInput
    (encodeValue Q.field) (value Q) (value P)

/-- The number of rounds of a reduction on a graph. -/
def GraphReduction.roundCount (R : GraphReduction P Q) (input : PlaneGraphInput) : ℕ :=
  R.roundPolynomial.eval (encodePlaneGraphInput input).length

/-- The next round of the structured reduction: that of `R`, cut off after
the rounds of `R`. -/
def GraphReduction.structuredNext (R : GraphReduction P Q) :
    PlaneGraphInput × List (List Q.field.K) → Option (List PlaneGraphInput) :=
  cappedNext R.next R.roundCount

theorem publicInputBits_size_ge (input : PlaneGraphInput) :
    (encodePlaneGraphInput input).length ≤
      SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input := by
  rw [publicInputBits_size]
  omega

/-- The public next-round machine on structured words. -/
def GraphReduction.nextProgram (R : GraphReduction P Q) :
    Program (PlaneGraphInput × List (List Q.field.K)) (Option (List PlaneGraphInput))
      (historyPairBits Q.field)
      (optionBitEncoding (listBitEncoding publicInputBits.toFinEncoding)) := by
  have h1 := TM2OutputSize.comp_polytime_witnesses (historyPair_write_polytime Q.field)
    R.nextPolynomialTime
  have h2 := TM2OutputSize.comp_polytime_witnesses h1 publicGHOption_to_framed_polytime
  exact Program.ofPolytime _ _ R.next (by
    refine tm2_congr h2 id (fun _ => rfl) (fun _ => rfl))

theorem GraphReduction.nextProgram_run (R : GraphReduction P Q)
    (pair : PlaneGraphInput × List (List Q.field.K)) :
    R.nextProgram.run pair = R.next pair := rfl

/-- The public recovery machine on structured words. -/
def GraphReduction.recoveryProgram (R : GraphReduction P Q) :
    Program (PlaneGraphInput × List (List Q.field.K)) P.field.K
      (historyPairBits Q.field) (fieldBits P.field) := by
  have h1 := TM2OutputSize.comp_polytime_witnesses (historyPair_write_polytime Q.field)
    R.recoveryPolynomialTime
  have h2 := TM2OutputSize.comp_polytime_witnesses h1 P.field.planar_hom_answer_reader
  exact Program.ofPolytime _ _ R.recover (by
    refine tm2_congr h2 id (fun _ => rfl) (fun _ => rfl))

theorem GraphReduction.recoveryProgram_run (R : GraphReduction P Q)
    (pair : PlaneGraphInput × List (List Q.field.K)) :
    R.recoveryProgram.run pair = R.recover pair := rfl

/-- The cut-off test `|history| < rounds`, as a structured program. -/
def GraphReduction.capProgram (R : GraphReduction P Q) :
    Program (PlaneGraphInput × List (List Q.field.K)) Bool
      (historyPairBits Q.field) boolBitEncoding := by
  let I := publicInputBits.toFinEncoding
  let H := listBitEncoding (listBitEncoding (fieldBits Q.field))
  let pair := historyPairBits Q.field
  let historyLength := (lengthFramedList (listBitEncoding (fieldBits Q.field))).comp
    (projectSecond I H)
  let sizeUnary := (physicalEncodingSizeUnary I).comp (projectFirst I H)
  let sizeBinary := unaryToBinary.comp sizeUnary
  let lengthBinary := (projectFirst natBitEncoding natBitEncoding).comp
    (naturalDivMod.comp (sizeBinary.fanout (constant pair natBitEncoding 3)))
  let lengthUnary := boundedBinaryToUnary.comp (lengthBinary.fanout sizeUnary)
  let roundsBinary := unaryToBinary.comp
    ((fixedNaturalPolynomialEval R.roundPolynomial).comp lengthUnary)
  exact lessThan.comp (historyLength.fanout roundsBinary)

theorem GraphReduction.capProgram_run (R : GraphReduction P Q)
    (pair : PlaneGraphInput × List (List Q.field.K)) :
    R.capProgram.run pair = decide (pair.2.length < R.roundCount pair.1) := by
  rcases pair with ⟨g, batches⟩
  have hsize : SymPlGH.BitEncoding.size publicInputBits.toFinEncoding g =
      3 * (encodePlaneGraphInput g).length := publicInputBits_size g
  have hlen : (3 * (encodePlaneGraphInput g).length) / 3 = (encodePlaneGraphInput g).length := by
    omega
  have hmin : min (encodePlaneGraphInput g).length (3 * (encodePlaneGraphInput g).length) =
      (encodePlaneGraphInput g).length := min_eq_left (by omega)
  simp [GraphReduction.capProgram, GraphReduction.roundCount, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, hsize, hlen, hmin]
  exact decide_eq_decide.mpr Iff.rfl

/-- The cut-off next round as a structured program. -/
def GraphReduction.structuredNextProgram (R : GraphReduction P Q) :
    Program (PlaneGraphInput × List (List Q.field.K)) (Option (List PlaneGraphInput))
      (historyPairBits Q.field)
      (optionBitEncoding (listBitEncoding publicInputBits.toFinEncoding)) :=
  (selectByBool (optionBitEncoding (listBitEncoding publicInputBits.toFinEncoding))).comp
    (R.capProgram.fanout (R.nextProgram.fanout (constant (historyPairBits Q.field)
      (optionBitEncoding (listBitEncoding publicInputBits.toFinEncoding)) none)))

theorem GraphReduction.structuredNextProgram_run (R : GraphReduction P Q)
    (pair : PlaneGraphInput × List (List Q.field.K)) :
    R.structuredNextProgram.run pair = R.structuredNext pair := by
  simp only [GraphReduction.structuredNextProgram, Program.comp_run, Program.fanout_run,
    selectByBool_run, GraphReduction.capProgram_run, GraphReduction.nextProgram_run,
    constant_run, GraphReduction.structuredNext, cappedNext]
  by_cases h : pair.2.length < R.roundCount pair.1 <;> simp [h]

theorem GraphReduction.roundCount_le (R : GraphReduction P Q) (input : PlaneGraphInput) :
    R.roundCount input ≤
      R.roundPolynomial.eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) :=
  polynomial_eval_mono _ (publicInputBits_size_ge input)

/-- Public query-word bounds give structured option-frame bounds. -/
theorem GraphReduction.structured_query_bit_bound (R : GraphReduction P Q) :
    ∃ bound : Polynomial ℕ, ∀ input rounds,
      rounds < R.roundPolynomial.eval
        (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) →
      (optionBitEncoding (listBitEncoding publicInputBits.toFinEncoding)).size
        (R.structuredNext (input, SymPlGH.Reduction.Exact.adaptiveAnswerTrace
          R.structuredNext (value Q) input rounds)) ≤
        bound.eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) := by
  obtain ⟨oldBound, hold⟩ := R.queryLengthBound
  obtain ⟨machine⟩ := publicGHOption_to_framed_polytime
  let outputBound := Polynomial.X + machine.time *
    Polynomial.C (TM2OutputSize.machinePushBudget machine.tm)
  have hword : ∀ v : Option (List PlaneGraphInput),
      (optionBitEncoding (listBitEncoding publicInputBits.toFinEncoding)).size v ≤
        outputBound.eval (encodeOption (encodeList encodePlaneGraphInput) v).length := by
    intro v
    have hmachine := TM2OutputSize.witness_output_length_le machine v
    change ((optionBitEncoding (listBitEncoding ghBits)).encode v).length ≤ _
    simpa only [outputBound, SymPlGH.BitEncoding.size, id_eq, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Nat.mul_comm] using hmachine
  refine ⟨outputBound.comp (oldBound + 1), ?_⟩
  intro input k _
  have hnone : (encodeOption (encodeList encodePlaneGraphInput)
      (none : Option (List PlaneGraphInput))).length = 1 := rfl
  have hpublic : (encodeOption (encodeList encodePlaneGraphInput)
      (R.structuredNext (input, SymPlGH.Reduction.Exact.adaptiveAnswerTrace
        R.structuredNext (value Q) input k))).length ≤
      oldBound.eval (encodePlaneGraphInput input).length + 1 := by
    rw [GraphReduction.structuredNext, cappedTrace_eq]
    by_cases hkc : k < R.roundCount input
    · rw [min_eq_left hkc.le]
      unfold cappedNext
      split_ifs
      · have h := hold input k hkc
        rw [answerTrace_eq_exact] at h
        omega
      · rw [hnone]
        omega
    · rw [min_eq_right (not_lt.mp hkc)]
      unfold cappedNext
      split_ifs with hlt
      · rcases trace_length_or_stop R.next (value Q) input (R.roundCount input) with h | h
        · simp only [h] at hlt
          exact absurd hlt (lt_irrefl _)
        · rw [h, hnone]
          omega
      · rw [hnone]
        omega
  have hsize : oldBound.eval (encodePlaneGraphInput input).length ≤
      oldBound.eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) :=
    polynomial_eval_mono oldBound (publicInputBits_size_ge input)
  calc
    _ ≤ outputBound.eval _ := hword _
    _ ≤ outputBound.eval (oldBound.eval (encodePlaneGraphInput input).length + 1) :=
      polynomial_eval_mono _ hpublic
    _ ≤ outputBound.eval ((oldBound + 1).eval
          (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input)) :=
      polynomial_eval_mono _ (by simp only [Polynomial.eval_add, Polynomial.eval_one]; omega)
    _ = _ := by simp only [Polynomial.eval_comp]

/-- Public answer-history bounds give structured history bounds. -/
theorem GraphReduction.structured_response_bit_bound (R : GraphReduction P Q) :
    ∃ bound : Polynomial ℕ, ∀ input rounds,
      rounds ≤ R.roundPolynomial.eval
        (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) →
      (listBitEncoding (listBitEncoding (fieldBits Q.field))).size
        (SymPlGH.Reduction.Exact.adaptiveAnswerTrace R.structuredNext (value Q) input rounds) ≤
        bound.eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input) := by
  obtain ⟨oldBound, hold⟩ := R.responseLengthBound
  obtain ⟨machine⟩ := historyPair_parse_polytime Q.field
  let pairBound := Polynomial.X + machine.time *
    Polynomial.C (TM2OutputSize.machinePushBudget machine.tm)
  let inputBound := Polynomial.X + oldBound + 3
  refine ⟨pairBound.comp inputBound, ?_⟩
  intro input k _
  rw [GraphReduction.structuredNext, cappedTrace_eq]
  have hm : min k (R.roundCount input) ≤ R.roundCount input := min_le_right _ _
  have hpublic := hold input (min k (R.roundCount input)) hm
  rw [answerTrace_eq_exact] at hpublic
  generalize SymPlGH.Reduction.Exact.adaptiveAnswerTrace R.next (value Q) input
    (min k (R.roundCount input)) = batches at hpublic ⊢
  have hpairLength :
      (encodePair encodePlaneGraphInput (encodeList (encodeList (encodeValue Q.field)))
        (input, batches)).length ≤ inputBound.eval (encodePlaneGraphInput input).length := by
    rw [encodePair_length]
    simp only [inputBound, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  have hmachine := TM2OutputSize.witness_output_length_le machine (input, batches)
  have hfield : (listBitEncoding (listBitEncoding (fieldBits Q.field))).size batches ≤
      (historyPairBits Q.field).size (input, batches) := by
    rw [prodBitEncoding_size]
    dsimp only
    omega
  have hsize := publicInputBits_size_ge input
  calc
    _ ≤ (historyPairBits Q.field).size (input, batches) := hfield
    _ ≤ pairBound.eval
          (encodePair encodePlaneGraphInput (encodeList (encodeList (encodeValue Q.field)))
            (input, batches)).length := by
      change ((historyPairBits Q.field).encode (input, batches)).length ≤ _
      simpa only [id_eq, pairBound, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, Nat.mul_comm] using hmachine
    _ ≤ pairBound.eval (inputBound.eval (encodePlaneGraphInput input).length) :=
      polynomial_eval_mono _ hpairLength
    _ ≤ pairBound.eval (inputBound.eval
          (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input)) :=
      polynomial_eval_mono _ (polynomial_eval_mono _ hsize)
    _ = _ := by simp only [Polynomial.eval_comp]

/-- **A reduction is a structured adaptive reduction** with the same oracle
calls and the same recovered value. -/
def GraphReduction.toStructured (R : GraphReduction P Q) :
    StructuredAdaptiveFiniteQuery publicInputBits.toFinEncoding publicInputBits.toFinEncoding
      (fieldBits P.field) (fieldBits Q.field) (value P) (value Q) where
  toAdaptiveFiniteQuery := {
    next := R.structuredNext
    recover := R.recover
    rounds := fun input =>
      R.roundPolynomial.eval (SymPlGH.BitEncoding.size publicInputBits.toFinEncoding input)
    correct := by
      intro input
      rw [GraphReduction.structuredNext, cappedTrace_eq, min_eq_right (R.roundCount_le input),
        ← answerTrace_eq_exact]
      exact R.correct input }
  roundPolynomial := R.roundPolynomial
  rounds_eq := fun _ => rfl
  nextProgram := R.structuredNextProgram
  nextProgram_run := R.structuredNextProgram_run
  recoveryProgram := R.recoveryProgram
  recoveryProgram_run := R.recoveryProgram_run
  queryBitBound := R.structured_query_bit_bound
  responseBitBound := R.structured_response_bit_bound

/-- A fixed plane graph: one vertex, no edges. -/
def fallbackPlaneGraph : PlaneGraphInput := by
  let graph : PlanarCounting.Statement.GraphCode := ⟨1, []⟩
  have hvalid : graph.Valid := by
    intro edge
    exact Fin.elim0 edge
  refine ⟨graph, hvalid, ⟨{
    point := fun _ => (0, 0)
    point_injective := ?_
    curve := fun edge => Fin.elim0 edge
    curve_zero := ?_
    curve_one := ?_
    interior_injective := ?_
    interior_avoids := ?_
  }⟩⟩
  · intro u v _
    exact Subsingleton.elim u v
  · intro edge
    exact Fin.elim0 edge
  · intro edge
    exact Fin.elim0 edge
  · intro edge
    exact Fin.elim0 edge
  · intro edge
    exact Fin.elim0 edge

/-- The promised oracle reduction of a reduction, between the fixed-field
graph problems. -/
def GraphReduction.toPromise (R : GraphReduction P Q) :
    PromisePolyTimeTuringReduction (fixedFieldPublicProblem P) (fixedFieldPublicProblem Q) :=
  R.toStructured.toPromiseReduction fallbackPlaneGraph (fixedFieldPublicProblem Q)
    (fun query => structuredEncodedProblem_valid_encode _ _ _ query)
    (fun query => structuredEncodedProblem_value_encode _ _ _ query)
    (Classical.choose (fixedFieldPublicProblem_answerBound Q))
    (Classical.choose_spec (fixedFieldPublicProblem_answerBound Q))

/-! ### The transfers -/

/-- **Section 2.3, the transfer of FP.** If the problem of `P` reduces to that
of `Q` and the problem of `Q` is in FP, then the problem of `P` is in FP. -/
theorem Reduces.hasPolynomialTimeAlgorithm (h : Reduces P Q)
    (algorithm : HasPolynomialTimeAlgorithm Q) : HasPolynomialTimeAlgorithm P := by
  obtain ⟨R⟩ := h
  let F := numberFieldEncoding Q.field.planarHomBasis
  let evaluator : Program PlaneGraphInput Q.field.K publicInputBits.toFinEncoding
      F.toFinEncoding :=
    (fp_publicValue_of_algorithm Q algorithm).toLocalProgram F.toFinEncoding (by intro _; rfl)
  have hevaluator (input : PlaneGraphInput) : evaluator.run input = value Q input := rfl
  obtain ⟨program, hprogram⟩ :=
    program_of_evaluator (GraphReduction.toStructured R) evaluator hevaluator fallbackPlaneGraph
  have hfp : PlanarHom.Complexity.FP publicInputBits
      (numberFieldEncoding P.field.planarHomBasis) (value P) :=
    (PlanarHom.Complexity.FP.ofLocalProgram program).congr hprogram
  exact hasPolynomialTimeAlgorithm_of_fp_publicValue P hfp

/-- **Section 2.3, the transfer of `#P`-hardness.** If the problem of `P`
reduces to that of `Q` and the problem of `P` is `#P`-hard, then the problem
of `Q` is `#P`-hard. -/
theorem Reduces.isTuringHard (h : Reduces P Q) (hard : IsTuringHard P) : IsTuringHard Q := by
  obtain ⟨R⟩ := h
  intro problem
  obtain ⟨outer⟩ := (isTuringHard_iff_structuredGHAdaptive P).mp hard problem
  let first := outer.toPromiseReduction ([] : List Bool) (fixedFieldPublicProblem P)
    (fun query => structuredEncodedProblem_valid_encode _ _ _ query)
    (fun query => structuredEncodedProblem_value_encode _ _ _ query)
    (Classical.choose (fixedFieldPublicProblem_answerBound P))
    (Classical.choose_spec (fixedFieldPublicProblem_answerBound P))
  let counting := first.transport (countingProblem problem.count) (fixedFieldPublicProblem P)
    (fun bits _ => ⟨bits, rfl⟩) (fun _ hx => hx) (fun bits _ =>
      (structuredEncodedProblem_value_encode bitstringEncoding natBitEncoding
        problem.count bits).symm) (fun _ _ => rfl)
  let reduction := (counting.trans (GraphReduction.toPromise R)).trans
    (fixedFieldPublicToBitOracle Q)
  exact Or.inr ⟨promisedReductionToGHAdaptiveOfGuard Q problem.count reduction
    (publicGraphCodeDecoder.toQueryGuard Q) fallbackPlaneGraph⟩

/-- **Section 2.3, two problems that reduce to each other.** Membership in FP
and `#P`-hardness each hold for both problems or for neither. -/
theorem Reduces.transfers_of_each_other (forward : Reduces P Q) (backward : Reduces Q P) :
    (HasPolynomialTimeAlgorithm P ↔ HasPolynomialTimeAlgorithm Q) ∧
      (IsTuringHard P ↔ IsTuringHard Q) :=
  ⟨⟨backward.hasPolynomialTimeAlgorithm, forward.hasPolynomialTimeAlgorithm⟩,
    ⟨forward.isTuringHard, backward.isTuringHard⟩⟩

end SymPlGH.Classification
