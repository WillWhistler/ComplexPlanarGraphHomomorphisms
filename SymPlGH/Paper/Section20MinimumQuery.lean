module

public import SymPlGH.Paper.Section20MinimumExact

/-!
# One query to the minimum-normalised block

Both queries keep the input graph. Recovery first restores the lift's
normalisation by one field power and multiplication. The original recovery
for the lift then applies, including at zero denominators.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact SymPlGH.Classification

variable {l r : ℕ} (P : Presentation l r) (c : P.field.K)

set_option backward.isDefEq.respectTransparency false in
/-- Each occurrence of an edge contributes one copy of the scalar. -/
theorem bareValue_edgeScaled (g : PlaneInput) :
    bareValue (P.edgeScaled c) g = c ^ g.val.edges.length * bareValue P g := by
  unfold bareValue
  simp only [Presentation.edgeScaled, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.mul_sum]

set_option backward.isDefEq.respectTransparency false in
/-- Restore a scaled bipartite value with the graph unchanged. -/
def bareEdgeScaledQuery (hc : c ≠ 0) :
    StructuredFiniteQuery publicInputBits publicInputBits (fieldBits P.field) (fieldBits P.field)
      (bareValue P) (bareValue (P.edgeScaled c)) := by
  let I := publicInputBits
  let V := valueBits P.field
  let read := PlaneInput.publicToNumericProgram.comp (projectFirst I V)
  let factor := (graphEdgeScalarPowerProgram P.field c⁻¹).comp read
  let recover := (bitizedFieldMultiplicationProgram P.field.toValueCodecPresentation).comp
      (factor.fanout (projectSecond I V))
  let reduction : ProgramRecovery I I V V (bareValue P) (bareValue (P.edgeScaled c)) := {
    transformProgram := Program.identity I
    recoverProgram := recover
    correct := by
      intro graph
      change (graphEdgeScalarPowerProgram P.field c⁻¹).run graph.val *
        (show P.field.K from bareValue (P.edgeScaled c) graph) = bareValue P graph
      rw [graphEdgeScalarPowerProgram_run, bareValue_edgeScaled, inv_pow, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hc), one_mul]
  }
  exact (reduction.toStructuredFiniteQuery 0).recodeValues
    (GHStatement.ghPublicAnswerReader P.field) (GHStatement.ghFieldAnswerToPublic P.field)
    (GHStatement.ghPublicAnswerReader_run P.field) (GHStatement.ghFieldAnswerToPublic_run P.field)

theorem bareEdgeScaledQuery_queries (hc : c ≠ 0) (g : PlaneInput) :
    (bareEdgeScaledQuery P c hc).queries g = [g] := rfl

end SymPlGH.TwoSorted

namespace SymPlGH.Structure.OrdinaryLift.Input

open PlanarCounting.Statement SymPlGH.Paper.Magnitudes SymPlGH.GHStatement SymPlGH.Classification

variable {q : ℕ} (I : Input q) {n : ℝ → ℕ} (adm : Admissible I.A n)

/-- A query to the minimum-normalised table on the input itself. -/
def minimumLift_query : PublicFiniteQuery I.P (I.minimumLift adm) :=
  let P := I.printedLift adm
  let c := undoScale I.P.field I.referenceScale_rational
  let h : c ≠ 0 := undoScale_ne_zero _ _
  (originalToEdgeScaledStructuredFiniteQuery P c h
    (GHStatement.value (I.minimumLift adm)) (GHStatement.value P) (value_edgeScale P c)).comp
    (I.blockQuery _ (I.printedMultiplicity_admissible adm))

theorem minimumLift_reduces :
    (∃ R : OracleReduction encodePlaneGraphInput (encodeValue I.P.field) encodePlaneGraphInput
        (encodeValue (I.minimumLift adm).field) (GHStatement.value (I.minimumLift adm))
        (GHStatement.value I.P),
      R.roundPolynomial = 1 ∧ ∀ input answers, R.next (input, answers) = some [input]) ∧
    Reduces I.P (I.minimumLift adm) ∧
      (HasPolynomialTimeAlgorithm (I.minimumLift adm) → HasPolynomialTimeAlgorithm I.P) :=
  ⟨⟨queryOracleReduction (I.minimumLift_query adm), rfl, fun _ _ => rfl⟩,
    reduces_of_publicFiniteQuery (I.minimumLift_query adm),
    hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _ (I.minimumLift_query adm)⟩

end SymPlGH.Structure.OrdinaryLift.Input

namespace SymPlGH.Structure.SortedLift.Input

open PlanarCounting.Statement SymPlGH.Paper.Magnitudes SymPlGH.GHStatement SymPlGH.Classification
open SymPlGH.Assembly SymPlGH.Reduction.Exact
open SymPlGH.TwoSorted (bareValue unmarkedPresentation)

variable {l r : ℕ} (I : Input l r) {n n' : ℝ → ℕ} (adm : Admissible I.rows.A n)
  (adm' : Admissible I.cols.A n')

/-- A single same-input query for the bipartite problem with named shores. -/
def minimumLift_query :
    StructuredFiniteQuery TwoSorted.publicInputBits TwoSorted.publicInputBits
      (fieldBits I.F) (fieldBits I.F)
      (bareValue (unmarkedPresentation I.F I.B)) (bareValue (I.minimumPres n n')) :=
  (TwoSorted.bareEdgeScaledQuery
    (I.liftPresWith (I.rows.printedMultiplicity n) (I.cols.printedMultiplicity n'))
    (undoScale I.F I.referenceScale_rational) (undoScale_ne_zero I.F I.referenceScale_rational)).comp
      (I.withoutMagnitudesBipartiteQuery _ _ (I.rows.printedMultiplicity_admissible I.H adm)
        (I.cols.printedMultiplicity_admissible I.H adm'))

/-- Transfer the query with named shores to the ordinary double. -/
def minimumLift_double_query :
    PublicFiniteQuery (EdgeProblem.sorted I.F I.B).member.2 (I.minimumLift n n').member.2 :=
  (TwoSorted.bareToPublicBlockFieldFiniteQuery (I.minimumPres n n')).comp
    ((I.minimumLift_query adm adm').comp
      (TwoSorted.publicBlockToBareFieldFiniteQuery (unmarkedPresentation I.F I.B)))

include adm adm' in
theorem minimumLift_reduces :
    (∃ R : OracleReduction TwoSorted.encodePlaneInput (encodeValue I.F)
        TwoSorted.encodePlaneInput (encodeValue I.F)
        (bareValue (I.minimumPres n n')) (bareValue (unmarkedPresentation I.F I.B)),
      R.roundPolynomial = 1 ∧ ∀ input answers, R.next (input, answers) = some [input]) ∧
    Reduces (EdgeProblem.sorted I.F I.B).member.2 (I.minimumLift n n').member.2 ∧
      (HasPolynomialTimeAlgorithm (I.minimumLift n n').member.2 →
        HasPolynomialTimeAlgorithm (EdgeProblem.sorted I.F I.B).member.2) := by
  let R := wordQueryOracleReduction TwoSorted.encodePlaneInput TwoSorted.encodePlaneInput_injective
    TwoSorted.wrapped_encodeTwoSortedPlaneInput TwoSorted.encodePlaneInput
    TwoSorted.encodePlaneInput_injective (I.minimumLift_query adm adm')
    (TwoSorted.bareValue_polynomialOutputSize (I.minimumPres n n'))
  exact ⟨⟨R, rfl, fun _ _ => rfl⟩,
    reduces_of_publicFiniteQuery (I.minimumLift_double_query adm adm'),
    hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _ (I.minimumLift_double_query adm adm')⟩

end SymPlGH.Structure.SortedLift.Input
