module

public import SymPlGH.Bridge.Group.GroupCopyScaledSeedRecovery
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPottsPrintedConnectivity
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalReduction
public import SymPlGH.Bridge.StructuredChallengeFiniteQuery
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Problem.Counting.CountingOneInThreeHardness
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctInstanceIdentityTrace
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Core.Finite.FiniteGroupCopyFeedback
public import SymPlGH.Bridge.FixedPairingVocabulary
public import SymPlGH.Bridge.GraphMatrixActualCSPGeneral
/-!
# Constant-scalar actual swaps as fixed CSP routing resources

A projective group-copy crossing can be used by the fixed actual CSP
compiler without first normalizing its scalar physically. The same
crossing is its projective reciprocal; the identity strand supplies
the inverse curl. All scalar factors remain visible to the compiler.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Diagram

/-- An exact diagonal seed and an actual constant-scalar swap suffice
for the physical CSP routing record. The swap scalar only needs to be
a unit in the supplied exact field. -/
noncomputable def FixedActualCSPRoutingResources.ofExactSeedAndConstantSwap
    {F : Type} [Field F] {d : ℕ}
    (palette : Palette F d) (L : WeightedLanguage F d)
    (seed : FixedActualCSPSeedResources palette L)
    (swapScalar : Fˣ)
    (swap : ActualPaletteFixedWidthOperator palette 2)
    (hswap : swap.val.operatorMatrix =
      weightedSwapMatrix (fun _ _ => (swapScalar : F))) :
    FixedActualCSPRoutingResources palette L where
  seed := seed
  weight := fun _ _ => (swapScalar : F)
  weight_nonzero := by
    intro _ _
    exact Units.ne_zero swapScalar
  crossing := swap
  crossing_matrix := hswap
  inverseCrossing := swap
  inverseCrossingScalar := swapScalar ^ 2
  inverseCrossing_matrix := by
    rw [hswap]
    congr 1
    funext x y
    rw [Units.val_pow_eq_pow_val]
    field_simp
  inverseCurl := actualPaletteFixedWidthIdentity palette 1
  inverseCurlScalar := swapScalar
  inverseCurl_matrix := by
    rw [actualPaletteFixedWidthIdentity_matrix]
    ext row column
    by_cases h : row = column <;>
      simp [Matrix.diagonal, h, Matrix.smul_apply, smul_eq_mul,
        Units.ne_zero swapScalar]

end SymPlGH.Bridge
