module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryCorrectedMaskExpansion
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryMaskAssignmentEquiv

/-!
# Corrected Pfaffian expansion over official Boolean assignments

The physical-mask expansion is reindexed by the exact finite
mask/assignment equivalence. The local minor on the right is the
same actual principal matrix used in the supported term theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open scoped Classical

variable {P : Presentation 2}

/-- The corrected signed packet expands over precisely the official
Boolean edge assignments, including unsupported assignments. -/
theorem planeInputOrdinaryCorrectedPfaffian_assignmentExpansion
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    let aux := ordinaryAuxiliaryPairCount tables input.val
    let localRecords :=
      ((planeInputOrdinarySparseDataProgram tables).run input).2.1
    let signing := ordinaryPlanarCorrectedWireSigning tables
    pfaffian (sparseQuadraticMatrix
      (input.val.edgeCount + aux)
      (localRecords ++ signing.records.run input)) =
      ∑ assignment : Fin input.val.edgeCount → Fin 2,
        (∏ edge ∈ ordinaryWireMaskOfAssignment assignment,
          ordinarySignedWireWeight (K := P.K)
            (ordinaryListVector input.val
              ((planeInputOrdinaryCorrectedMaskProgram tables).run
                input) edge)) *
          pfaffian (ordinaryPrincipalLocalMatrix tables signing input
            (ordinaryWireMaskOfAssignment assignment)) := by
  dsimp only
  have hexp := planeInputOrdinaryCorrectedPfaffian_maskExpansion
    tables input
  dsimp only at hexp
  rw [ordinaryWireMaskSum_eq_assignmentSum] at hexp
  simpa only [ordinaryPrincipalLocalMatrix,
    ordinaryPrincipalLocalSupport,
    planeInputOrdinarySignedSparseDataProgram_run] using hexp

end SymPlGH.Bridge.Gaussian
