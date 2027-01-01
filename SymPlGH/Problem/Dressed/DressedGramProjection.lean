module

public import SymPlGH.Problem.Actual.ActualCrossAdjoint
public import SymPlGH.Problem.Actual.ActualCrossGramProjection

/-!
# The saturated ratio of a dressed block and its top projection

Dressing by a saturated table gives a point in the original
cross cone. The exact adjoint lies in the reverse cone.
The normalized spectral construction therefore applies to the
same original palette.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.TypedPendant SymPlGH SymPlGH.Bridge
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- A saturated quotient of the dressed Gram matrix exists. -/
theorem exists_dressedGramSaturatedQuotient
    {shore : Fin 2} (large : 1 < Fintype.card (Dom shore))
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (zeroFree : ∀ i j, D.core i j ≠ 0)
    (normalizer : Qbar) (live : normalizer ≠ 0)
    (hermitian : ((normalizer • (D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N))).map
      qbarComplexEmbedding).IsHermitian)
    (nonnegative : ∀ i, 0 ≤ hermitian.eigenvalues i)
    (bounded : ∀ i, hermitian.eigenvalues i ≤ 1)
    (topSupport : ∀ p : Dom 0 × Dom 1,
      (∑ i : Dom 0, if hermitian.eigenvalues i = 1 then
        (hermitianSpectralLine hermitian i * (D.dressedCrossTable N).map qbarComplexEmbedding) p.1 p.2
        else 0) ≠ 0) :
    ∃ top : Dom 0 × Dom 1 → Qbarˣ,
      (∀ p, qbarComplexEmbedding (top p : Qbar) = ∑ i : Dom 0, if hermitian.eigenvalues i = 1 then
        (hermitianSpectralLine hermitian i * (D.dressedCrossTable N).map qbarComplexEmbedding) p.1 p.2
        else 0) ∧
      ∃ target : Dom 0 × Dom 1 → Qbarˣ,
        D.RespectsActualCrossRelations target ∧
        ∀ p, (target p : Qbar) = D.dressedCrossTable N p.1 p.2 / (top p : Qbar) := by
  let A := D.dressedCrossTable N
  have forward := D.dressedCrossTable_mem_actualBinaryConeClosure large N relations
  have reverse := D.polynomialClosure_actualBinaryCone_adjoint forward
  have gram : (normalizer • (A * exactCrossAdjoint A)).map qbarComplexEmbedding =
      qbarComplexEmbedding normalizer • (A.map qbarComplexEmbedding * (A.map qbarComplexEmbedding)ᴴ) := by
    rw [Matrix.map_smul' _ _ _ (map_mul qbarComplexEmbedding), Matrix.map_mul, exactCrossAdjoint_complex]
  have support (p : Dom 0 × Dom 1) : A p.1 p.2 ≠ 0 :=
    mul_ne_zero ((map_ne_zero F.intoQbar).mpr (D.nativeTable_zeroFree zeroFree p.1 p.2)) (Units.ne_zero _)
  obtain ⟨top, topRead, quotient⟩ := D.exists_saturatedQuotient_of_normalizedGram
    large A (exactCrossAdjoint A) forward reverse qbarComplexEmbedding normalizer live gram hermitian
    nonnegative bounded support topSupport
  refine ⟨top, topRead, (fun p => Units.mk0 (A p.1 p.2) (support p) / top p), quotient, fun _ => ?_⟩
  simp only [Units.val_div_eq_div_val, Units.val_mk0, A]

end SymPlGH.TwoSorted.TwinPhaseCompletionData
