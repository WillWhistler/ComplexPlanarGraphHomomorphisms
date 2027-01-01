module

public import SymPlGH.Problem.TwoSorted.TwoSortedWeightedOrdinaryValue
public import SymPlGH.Problem.TwoSorted.TwoSortedBareHardness
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer

/-!
# Evaluation of a sorted double through its symmetric block

With the same interaction on the two shores, a sorted query
can forget the shore labels after numbering the vertices. Each
original occurrence contributes precisely the symmetric edge factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity (numberFieldEncoding)
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

variable {q : ℕ} (P : Presentation q)

/-- The fixed matrix as a two-sorted interaction with no unary
fields. Both shores have the original colour numbering. -/
def sortedDouble : TwoSorted.Presentation q q :=
  ⟨P.field,P.interaction.table,[],[]⟩

/-- Forgetting the vertex shores leaves the bare block sum exact.
This statement includes disconnected graphs and isolated vertices. -/
theorem sortedDouble_bareValue (input : TwoSorted.PlaneInput) :
    TwoSorted.bareValue (sortedDouble P) input = value P input.toOrdinaryInput := by
  rw [TwoSorted.bareValue_eq_edgeTableValue]
  have compare := TwoSorted.weightedEdgeTableValue_eq_ordinary input P.interaction.table
    (fun _ _ => 1) (fun _ _ => 1)
  rw [TwoSorted.edgeTableValue]
  have one : input.joinVertexFunction (fun _ (_ : Fin q) => (1 : P.field.K))
      (fun _ _ => 1) = fun _ _ => 1 := by
    funext v a
    unfold TwoSorted.PlaneInput.joinVertexFunction
    cases finSumFinEquiv.symm v <;> rfl
  rw [one] at compare
  refine compare.trans ?_
  unfold vertexWeightedGraphSum value
  apply Finset.sum_congr (by ext _; simp)
  intro assignment _
  simp


abbrev SymmetricToSortedDouble.ValueBits := (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
open SymmetricToSortedDouble

/-- The sorted query writes an ordinary public word by shifting
right vertex numbers. The exact one-query answer needs no correction. -/
def sortedDoubleToOriginalFiniteQuery :
    StructuredFiniteQuery TwoSorted.publicInputBits publicInputBits.toFinEncoding
      (ValueBits P) (ValueBits P) (TwoSorted.bareValue (sortedDouble P)) (value P) := by
  let preserving : ProgramParsimonious TwoSorted.publicInputBits publicInputBits.toFinEncoding
      (TwoSorted.bareValue (sortedDouble P)) (value P) :=
    { transformProgram := Program.ofPolytime _ _ TwoSorted.PlaneInput.toOrdinaryInput
        TwoSorted.PlaneInput.toOrdinaryBitized_polytime
      correct := fun input => (sortedDouble_bareValue P input).symm }
  exact (ProgramRecovery.ofParsimonious (ValueBits P) preserving).toStructuredFiniteQuery 0

/-- Any #P-hardness witness at the sorted double transfers to
the public symmetric problem. -/
theorem isTuringHard_of_sortedDouble
    (hard : IsTuringHard (sortedDouble P).symmetricBlockPresentation) :
    IsTuringHard P :=
  isTuringHard_of_publicFiniteQuery _ P
    ((sortedDoubleToOriginalFiniteQuery P).comp (TwoSorted.publicBlockToBareFieldFiniteQuery (sortedDouble P))) hard

end SymPlGH.GHStatement
