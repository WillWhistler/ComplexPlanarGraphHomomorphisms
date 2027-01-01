module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryFullPrincipalContraction
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryOnePfaffianAssembly

/-!
# Concrete one-Pfaffian ordinary matchgate evaluator

The planar signing and corrected phase are costed programs. Their
contraction identity is proved for the actual sparse packet, so the
certified fixed-field Pfaffian backend yields the literal challenge
FP branch for each supplied bordered-matchgate palette.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian

variable {P : Presentation 2}

/-- The concrete corrected signing satisfies the original assembly
contract for every planar input and every actual compiler dimension. -/
theorem ordinary_planar_corrected_contraction_identity
    (tables : OrdinaryBorderedMatchgatePalette P) :
    OrdinaryPlanarContractionIdentity tables
      (ordinaryPlanarCorrectedWireSigning tables)
      (planeInputOrdinaryCorrectedPhaseProgram tables) := by
  intro input m hmode
  have hactual :
      ((planeInputOrdinarySignedSparseDataProgram tables
        (ordinaryPlanarCorrectedWireSigning tables)).run input).1 =
      List.range (2 * (input.val.edgeCount +
        ordinaryAuxiliaryPairCount tables input.val)) := by
    change (rawCodeOrdinaryEvenModeRangeProgram tables).run
      input.val = _
    exact rawCodeOrdinaryEvenModeRange_explicit
      tables input.val input.property.1
  have hlength := congrArg List.length (hmode.symm.trans hactual)
  simp only [List.length_range] at hlength
  have hm : m = input.val.edgeCount +
      ordinaryAuxiliaryPairCount tables input.val := by omega
  subst m
  simpa only [planeInputOrdinarySignedSparseDataProgram_run]
    using ordinaryHolant_eq_correctedPfaffian tables input

/-- An ordinary bordered-matchgate presentation has an exact
polynomial-time evaluator for every planar bipartite instance. -/
theorem ordinaryBorderedMatchgate_hasPolynomialTimeAlgorithm
    (tables : OrdinaryBorderedMatchgatePalette P) :
    HasPolynomialTimeAlgorithm P :=
  ordinaryOnePfaffianAssembly_hasPolynomialTimeAlgorithm
    tables (ordinaryPlanarCorrectedWireSigning tables)
      (planeInputOrdinaryCorrectedPhaseProgram tables)
      (ordinary_planar_corrected_contraction_identity tables)

end SymPlGH.Bridge.Gaussian
