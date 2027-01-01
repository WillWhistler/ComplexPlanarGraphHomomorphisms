module

public import SymPlGH.Problem.Source.SourceBiasedPositiveFiniteQuery
public import SymPlGH.Problem.Counting.CountingPositiveOneInThreeSignedNandBridge
public import SymPlGH.Problem.Source.SourceFieldBatch
public import PlanarHom.MixedColorReindex

/-!
# Challenge counting source for positive biased Boolean interactions

The exact public one-in-three anchor first reaches rational signed-NAND.
The charged field-descent reduction transfers that source to the fixed
number field, a Boolean/Fin-two colour reindex preserves every value,
and the costed biased-factor reduction completes the planar mixed-code
chain. The source remains the challenge's own accepting-path class.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.Problem.PositiveOneInThreeSignedNandBridge
open SymPlGH
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.BiasedPositiveHardness
open PlanarHom.ProperColoringPottsReduction
variable {K : Type} [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
variable {dimension : ℕ}

/-- Every challenge counting problem has a source-paid finite-query
reduction to an exact positive biased Boolean mixed language. -/
theorem countingProblem_to_biasedFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K) (ι : K →+* ℝ)
    (B : Matrix Bool Bool K) (hs : ∀ i j, B i j = B j i)
    (hpos : ∀ i j, 0 < ι (B i j))
    (hbias : B false false ≠ B true true)
    (hdet : B false false * B true true ≠ B false true ^ 2)
    (problem : SymPlGH.Statement.CountingProblem) :
    Nonempty (StructuredFiniteQuery
      bitstringEncoding
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      natBitEncoding (numberFieldEncoding basis).toFinEncoding
      problem.count
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => matrixFin B)
          (noUnary (Fin 2)) (fun _ => 1) g.val)) := by
  obtain ⟨start⟩ := countingProblem_to_signedNandFiniteQuery problem
  let field := fieldDescentStructuredFiniteQuery rationalBasis basis
    (Algebra.ofId ℚ K) PlanarHom.SignedNandNumeric.matrices
    PlanarHom.SignedNandNumeric.unaries (fun _ => 1)
  have hm : (fun (l : Fin 1) i j =>
      (Algebra.ofId ℚ K) (PlanarHom.SignedNandNumeric.matrices l i j)) =
      (fun _ : Fin 1 => nandMatrix (K := K)) := by
    funext l i j
    cases i <;> cases j <;>
      simp [PlanarHom.SignedNandNumeric.matrices, nandMatrix,
        PlanarHom.SignedNandExactOneClause.nandWeight]
  have hu : (fun (l : Fin 1) i =>
      (Algebra.ofId ℚ K) (PlanarHom.SignedNandNumeric.unaries l i)) =
      (fun _ : Fin 1 => negativeUnary (K := K)) := by
    funext l i
    cases i <;>
      simp [PlanarHom.SignedNandNumeric.unaries, negativeUnary,
        PlanarHom.SignedNandExactOneClause.centerActivity]
  have field' : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 1))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 1))
      (numberFieldEncoding rationalBasis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 1} =>
        totalEvaluation PlanarHom.SignedNandNumeric.matrices
          PlanarHom.SignedNandNumeric.unaries (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid 1 1} =>
        totalEvaluation (fun _ : Fin 1 => nandMatrix (K:=K))
          (fun _ : Fin 1 => negativeUnary (K:=K)) (fun _ => 1) g.val) := by
    simpa only [hm, hu, map_one] using field
  have hcolor (g : {g : MixedCode // g.PlanarValid 1 1}) :
      totalEvaluation (fun _ : Fin 1 => nandMatrix (K:=K))
        (fun _ : Fin 1 => negativeUnary (K:=K)) (fun _ => 1) g.val =
      totalEvaluation (fun _ : Fin 1 => nandFin (K:=K))
        (fun _ : Fin 1 => negativeFin (K:=K)) (fun _ => 1) g.val := by
    rw [totalEvaluation_valid _ _ _ _ g.property.1,
      totalEvaluation_valid _ _ _ _ g.property.1]
    exact (evaluate_colorReindex finTwoEquiv g.val g.property.1
      (fun _ : Fin 1 => nandMatrix (K:=K))
      (fun _ : Fin 1 => negativeUnary (K:=K))
      (fun _ => 1)).symm
  have hfun :
      (fun g : {g : MixedCode // g.PlanarValid 1 1} =>
        totalEvaluation (fun _ : Fin 1 => nandMatrix (K:=K))
          (fun _ : Fin 1 => negativeUnary (K:=K)) (fun _ => 1) g.val) =
      (fun g : {g : MixedCode // g.PlanarValid 1 1} =>
        totalEvaluation (fun _ : Fin 1 => nandFin (K:=K))
          (fun _ : Fin 1 => negativeFin (K:=K)) (fun _ => 1) g.val) :=
    funext hcolor
  rw [hfun] at field'
  obtain ⟨biased⟩ := biased_positive_structured basis ι B hs hpos hbias hdet
  exact ⟨biased.comp (field'.comp start)⟩

end SymPlGH.Problem.PositiveOneInThreeSignedNandBridge
