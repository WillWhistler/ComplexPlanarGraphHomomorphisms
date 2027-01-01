module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryLocallyEvenVertexProduct
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryLocallyEvenPrincipalProduct
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryLocallyEvenSignAlignment

/-!
# Every locally even ordinary term equals its corrected principal term

This equality includes singular chart entries and zero coefficients.
The two occurrences of the actual principal permutation sign cancel.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

variable {P : Presentation 2}

/-- A locally even term equals the corrected principal term. -/
theorem ordinaryLocallyEvenTerm_eq_correctedPrincipalTerm
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment)
    (mask : Finset (Fin input.val.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask) :
    let signing := ordinaryPlanarCorrectedWireSigning tables
    let phase : P.K :=
      if (planeInputOrdinaryCorrectedPhaseProgram tables).run input
      then -1 else 1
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
  intro signing phase wireProduct
  let blocks := ordinaryLocallyEvenBlockFamily tables signing
    input assignment heven
  let blockProduct : P.K :=
    (blocks.map fun block => pfaffian block.matrix).prod
  let haux := ordinaryLocallyEven_auxiliaryCount_even
    tables input assignment heven
  let order := ordinaryEvenAuxiliaryVertexToPrincipalPerm
    tables input.val input.property.1 assignment haux mask
      hoccupation
  let sign : P.K := (((order.sign : ℤ) : P.K))
  have hterm :
      (input.val.left.map
          (rowValue P.palette.left assignment)).prod *
        (input.val.right.map
          (rowValue P.palette.right assignment)).prod =
      (planeInputOrdinaryScalarProductProgram tables).run input *
        blockProduct :=
    ordinaryLocallyEvenTerm_eq_scalar_mul_blockProduct
      tables signing input assignment heven
  have hprincipal :
      pfaffian (ordinaryPrincipalLocalMatrix
        tables signing input mask) =
        sign * blockProduct :=
    ordinaryLocallyEvenPrincipalPfaffian_blockProduct
      tables signing input assignment heven mask hoccupation
  have hsign : phase * wireProduct = sign :=
    ordinaryLocallyEven_correctedSign_eq_principalSign
      tables input assignment heven mask hoccupation
  have hsignSq : sign * sign = 1 := by
    rcases Int.units_eq_one_or order.sign with h | h <;>
      simp [sign, h]
  calc
    (input.val.left.map
        (rowValue P.palette.left assignment)).prod *
      (input.val.right.map
        (rowValue P.palette.right assignment)).prod =
        (planeInputOrdinaryScalarProductProgram tables).run input *
          blockProduct := hterm
    _ = phase *
          (planeInputOrdinaryScalarProductProgram tables).run input *
          (wireProduct *
            pfaffian (ordinaryPrincipalLocalMatrix
              tables signing input mask)) := by
        rw [hprincipal]
        calc
          (planeInputOrdinaryScalarProductProgram tables).run input *
              blockProduct =
              (planeInputOrdinaryScalarProductProgram tables).run input *
                ((sign * sign) * blockProduct) := by
              rw [hsignSq, one_mul]
          _ = phase *
              (planeInputOrdinaryScalarProductProgram tables).run input *
                (wireProduct * (sign * blockProduct)) := by
              rw [← hsign]
              ring

end SymPlGH.Bridge.Gaussian
