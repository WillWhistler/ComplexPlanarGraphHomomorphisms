module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryLocallyEvenPrincipalTerm
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryCorrectedAssignmentExpansion

/-!
# Full ordinary planar matchgate contraction

Every official Boolean assignment matches one term of the physical
mask expansion. Locally even terms use the signed vertex-block
identity, including zero chart values. All other terms vanish on
both sides. The finite sum is therefore one corrected Pfaffian.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open scoped Classical

variable {P : Presentation 2}

/-- The exact termwise identity for every official Boolean edge
assignment, without a chart-support or parity hypothesis. -/
theorem ordinaryTerm_eq_correctedPrincipalTerm
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2) :
    let signing := ordinaryPlanarCorrectedWireSigning tables
    let phase : P.K :=
      if (planeInputOrdinaryCorrectedPhaseProgram tables).run input
      then -1 else 1
    let mask := ordinaryWireMaskOfAssignment assignment
    let wireProduct : P.K :=
      ∏ edge ∈ mask,
        ordinarySignedWireWeight
          (ordinaryListVector input.val
            ((planeInputOrdinaryCorrectedMaskProgram tables).run
              input) edge)
    (input.val.left.map
        (rowValue P.palette.left assignment)).prod *
      (input.val.right.map
        (rowValue P.palette.right assignment)).prod =
      phase *
        (planeInputOrdinaryScalarProductProgram tables).run input *
          (wireProduct *
            pfaffian (ordinaryPrincipalLocalMatrix
              tables signing input mask)) := by
  intro signing phase mask wireProduct
  have hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask := by
    rw [← ordinaryAssignmentOfWireMask_ofAssignment assignment]
    exact ordinaryAssignmentOfWireMask_occupation mask
  by_cases heven : OrdinaryLocallyEven tables input assignment
  · exact ordinaryLocallyEvenTerm_eq_correctedPrincipalTerm
      tables input assignment heven mask hoccupation
  · have hterm := ordinaryHolantSummand_zero_of_not_locallyEven
      tables input assignment heven
    have hpf := ordinaryPrincipalLocalPfaffian_zero_of_not_locallyEven
      tables signing input assignment mask hoccupation heven
    rw [hterm, hpf]
    ring

/-- The corrected costed whole matrix gives the exact public
ordinary Holant value on every planar input, including singular
charts and odd auxiliary totals. -/
theorem ordinaryHolant_eq_correctedPfaffian
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    let aux := ordinaryAuxiliaryPairCount tables input.val
    let localRecords :=
      ((planeInputOrdinarySparseDataProgram tables).run input).2.1
    let signing := ordinaryPlanarCorrectedWireSigning tables
    holant P.palette input.val =
      (if (planeInputOrdinaryCorrectedPhaseProgram tables).run input
        then (-1 : P.K) else 1) *
        (planeInputOrdinaryScalarProductProgram tables).run input *
          pfaffian (sparseQuadraticMatrix
            (input.val.edgeCount + aux)
            (localRecords ++ signing.records.run input)) := by
  intro aux localRecords signing
  let phase : P.K :=
    if (planeInputOrdinaryCorrectedPhaseProgram tables).run input
      then -1 else 1
  let scalar : P.K :=
    (planeInputOrdinaryScalarProductProgram tables).run input
  let term (assignment : Fin input.val.edgeCount → Fin 2) : P.K :=
    (∏ edge ∈ ordinaryWireMaskOfAssignment assignment,
      ordinarySignedWireWeight (K := P.K)
        (ordinaryListVector input.val
          ((planeInputOrdinaryCorrectedMaskProgram tables).run
            input) edge)) *
      pfaffian (ordinaryPrincipalLocalMatrix
        tables signing input
          (ordinaryWireMaskOfAssignment assignment))
  have hpoint (assignment : Fin input.val.edgeCount → Fin 2) :
      (input.val.left.map
          (rowValue P.palette.left assignment)).prod *
        (input.val.right.map
          (rowValue P.palette.right assignment)).prod =
      phase * scalar * term assignment :=
    ordinaryTerm_eq_correctedPrincipalTerm
      tables input assignment
  calc
    holant P.palette input.val =
      ∑ assignment : Fin input.val.edgeCount → Fin 2,
        (input.val.left.map
          (rowValue P.palette.left assignment)).prod *
        (input.val.right.map
          (rowValue P.palette.right assignment)).prod := rfl
    _ = ∑ assignment : Fin input.val.edgeCount → Fin 2,
          phase * scalar * term assignment := by
      apply Finset.sum_congr rfl
      intro assignment _
      exact hpoint assignment
    _ = phase * scalar *
          (∑ assignment : Fin input.val.edgeCount → Fin 2,
            term assignment) := by
      rw [Finset.mul_sum]
    _ = phase * scalar *
          pfaffian (sparseQuadraticMatrix
            (input.val.edgeCount + aux)
            (localRecords ++ signing.records.run input)) := by
      congr 1
      exact (planeInputOrdinaryCorrectedPfaffian_assignmentExpansion
        tables input).symm

end SymPlGH.Bridge.Gaussian
