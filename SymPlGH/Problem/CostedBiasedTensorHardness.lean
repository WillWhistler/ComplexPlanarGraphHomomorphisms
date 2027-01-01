module

public import SymPlGH.Problem.Source.SourceBiasedTensorOverfieldBatch
public import SymPlGH.Problem.BiasedPositiveCountingAnchor
public import SymPlGH.Problem.Ordinary.OrdinaryCostedPublicFiniteQuery
public import SymPlGH.Problem.CostedCubeTensor
public import PlanarHom.MixedColorReindex

/-!
# Public hardness of biased factors in the costed family

A selected costed matrix has its own generated exact field. The
algebraic overfield construction extracts a biased Boolean factor;
the challenge counting source reaches that factor, and the costed
family writer reaches the original public GH oracle.
-/

@[expose] public section

noncomputable section
open Classical

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.BiasedPositiveHardness
open PlanarHom.BooleanTensorSourceAssembly
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.ClosedMatrixFamily PlanarHom.LogarithmicSupport
open SymPlGH.Problem.PositiveOneInThreeSignedNandBridge
open SymPlGH.Reduction.Exact

/-- A costed biased-factor certificate for a real language gives a
finite-query reduction from every challenge counting problem. -/
theorem countingFiniteQueries_of_biasedSource
    {q bt ut : ℕ} (L : RealLanguage q bt ut)
    (source : Nonempty (BiasedBooleanStructuredReduction L))
    (problem : CountingProblem) :
    Nonempty (StructuredFiniteQuery
      SymPlGH.bitstringEncoding
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid bt ut))
      SymPlGH.natBitEncoding
      (numberFieldEncoding L.basis).toFinEncoding
      problem.count
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation L.matricesK L.unariesK L.weightsK g.val)) := by
  obtain ⟨r⟩ := source
  letI : FiniteDimensional ℚ r.field := r.finite
  let ordinary : SymPlGH.Statement.CountingProblem := {
    witnessLength := problem.witnessLength
    accepts := problem.accepts
    verifier := problem.verifier }
  obtain ⟨anchor⟩ := countingProblem_to_biasedFiniteQuery
    r.basis r.field.val.toRingHom r.matrix r.symmetric r.positive
      r.biased r.determinant ordinary
  have hcolor (g : {g : MixedCode // g.PlanarValid 1 0}) :
      totalEvaluation (fun _ : Fin 1 => matrixFin r.matrix)
        (noUnary (Fin 2)) (fun _ => 1) g.val =
      totalEvaluation (fun _ : Fin 1 => r.matrix)
        (fun u : Fin 0 => u.elim0) (fun _ => 1) g.val := by
    rw [totalEvaluation_valid _ _ _ _ g.property.1,
      totalEvaluation_valid _ _ _ _ g.property.1]
    have hm : (fun (_ : Fin 1) i j =>
        r.matrix (finTwoEquiv i) (finTwoEquiv j)) =
        (fun _ : Fin 1 => matrixFin r.matrix) := by
      funext l i j
      rfl
    have hu : (fun (l : Fin 0) (i : Fin 2) =>
        (Fin.elim0 l : Bool → r.field) (finTwoEquiv i)) =
        noUnary (Fin 2) := by
      funext l
      exact l.elim0
    simpa only [hm, hu] using
      (evaluate_colorReindex finTwoEquiv g.val g.property.1
        (fun _ : Fin 1 => r.matrix) (fun u : Fin 0 => u.elim0)
        (fun _ => 1))
  have hfun :
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => matrixFin r.matrix)
          (noUnary (Fin 2)) (fun _ => 1) g.val) =
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => r.matrix)
          (fun u : Fin 0 => u.elim0) (fun _ => 1) g.val) :=
    funext hcolor
  rw [hfun] at anchor
  have hcount : ordinary.count = problem.count := rfl
  exact ⟨by simpa only [hcount] using r.reduction.comp anchor⟩

/-- A biased factor in an algebraic tensor decomposition of one
selected costed matrix makes the original public GH problem hard. -/
theorem costedBiasedTensor_isTuringHard
    {q d : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hw : ∀ i, φ (L.weightsK i) = 1)
    (hunit : ∀ i, L.weights i = 1)
    (N : Matrix (Fin q) (Fin q) ℝ)
    (hN : N ∈ L.ordinaryCostedFamily)
    (e : Fin q ≃ PlanarHom.Boolean.Cube d)
    (F : Fin d → Matrix Bool Bool ℝ)
    (hF : ∀ r, (F r).PosDef)
    (hpos : ∀ r i j, 0 < F r i j)
    (halg : ∀ r i j, IsAlgebraic ℚ (F r i j))
    (γ : ℝ) (hγ : 0 < γ) (hγalg : IsAlgebraic ℚ γ)
    (hsource : Matrix.reindex e e N =
      γ • PlanarHom.CubeTensorExponential.tensor F)
    (hbias : ∃ r, F r false false ≠ F r true true) :
    IsTuringHard P := by
  let V := ordinaryCostedUnitLanguage L N hN
  have hVsource : Matrix.reindex e e (V.matrices 0) =
      γ • PlanarHom.CubeTensorExponential.tensor F := by
    simpa only [V, ordinaryCostedUnitLanguage, unitLanguage] using hsource
  have source : Nonempty (BiasedBooleanStructuredReduction V) :=
    scaled_tensor_source_structured V (fun _ => rfl) (0 : Fin 1)
      e F hF hpos halg γ hγ hγalg hVsource hbias
  exact isTuringHard_of_ordinaryCostedFamilyFiniteQueries
    P L φ hM hw hunit N hN
      (fun problem => countingFiniteQueries_of_biasedSource V source problem)

/-- Public nonhardness makes every factor in any supplied positive
algebraic costed tensor decomposition diagonally balanced. -/
theorem costedTensorFactors_unbiased_of_notTuringHard
    {q d : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hw : ∀ i, φ (L.weightsK i) = 1)
    (hunit : ∀ i, L.weights i = 1)
    (N : Matrix (Fin q) (Fin q) ℝ)
    (hN : N ∈ L.ordinaryCostedFamily)
    (e : Fin q ≃ PlanarHom.Boolean.Cube d)
    (F : Fin d → Matrix Bool Bool ℝ)
    (hF : ∀ r, (F r).PosDef)
    (hpos : ∀ r i j, 0 < F r i j)
    (halg : ∀ r i j, IsAlgebraic ℚ (F r i j))
    (γ : ℝ) (hγ : 0 < γ) (hγalg : IsAlgebraic ℚ γ)
    (hsource : Matrix.reindex e e N =
      γ • PlanarHom.CubeTensorExponential.tensor F)
    (hnot : ¬ IsTuringHard P) :
    ∀ r, F r false false = F r true true := by
  intro r
  by_contra hneq
  exact hnot (costedBiasedTensor_isTuringHard P L φ hM hw hunit N hN
    e F hF hpos halg γ hγ hγalg hsource ⟨r, hneq⟩)

/-- A connected nonnegative positive-definite selected matrix has a
positive algebraic Boolean tensor decomposition with balanced factors
under the literal public nonhardness hypothesis. -/
theorem costedConnectedBalancedTensor_of_publicNonhard
    {q : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hw : ∀ i, φ (L.weightsK i) = 1)
    (hunit : ∀ i, L.weights i = 1)
    (hne : ∃ H, Admissible L.ordinaryCostedFamily H)
    (hnot : ¬ IsTuringHard P)
    (N : Matrix (Fin q) (Fin q) ℝ)
    (hN : N ∈ L.ordinaryCostedFamily)
    (hpd : N.PosDef) (hnn : ∀ i j, 0 ≤ N i j)
    (hconn : (offDiagonalSupport N hpd.1).Connected) :
    ∃ d : ℕ, ∃ e : Fin q ≃ PlanarHom.Boolean.Cube d,
      ∃ γ : ℝ, ∃ F : Fin d → Matrix Bool Bool ℝ,
        0 < γ ∧ IsAlgebraic ℚ γ ∧
        (∀ r, (F r).PosDef ∧ (∀ i j, 0 < F r i j) ∧
          (∀ i j, IsAlgebraic ℚ (F r i j)) ∧
          F r false false = F r true true) ∧
        Matrix.reindex e e N =
          γ • PlanarHom.CubeTensorExponential.tensor F := by
  obtain ⟨d, e, γ, F, hγ, hγalg, hF, hsource⟩ :=
    costedConnectedPositiveTensor_of_publicNonhard
      P L φ hM hw hunit hne hnot N hN hpd hnn hconn
  have hbalanced : ∀ r, F r false false = F r true true :=
    costedTensorFactors_unbiased_of_notTuringHard P L φ hM hw hunit
      N hN e F (fun r => (hF r).1)
      (fun r i j => (hF r).2.1 i j)
      (fun r i j => (hF r).2.2 i j)
      γ hγ hγalg hsource hnot
  refine ⟨d, e, γ, F, hγ, hγalg, ?_, hsource⟩
  intro r
  exact ⟨(hF r).1, (hF r).2.1, (hF r).2.2, hbalanced r⟩

end SymPlGH.GHStatement
