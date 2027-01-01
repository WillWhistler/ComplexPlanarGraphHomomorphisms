module

public import SymPlGH.Core.XZZPhysicalEndpointDet
public import SymPlGH.Bridge.XZZRationalTwoGridSelectedCoefficient
public import SymPlGH.Complexity.Structured.FramedListGather
public import SymPlGH.Complexity.Structured.RationalListSum

/-!
# Paid readout for the selected XZZ coefficient sum

XZZ Equation (4) sums every coefficient whose cycle-middle and
cross-zero exponents vanish. The interpolation solver produces all
coefficients in physical row order. A source-supplied list of selected
indices is gathered from that output and summed by standard TM2
programs. The graph printer must produce that list from its six-count
histogram schedule.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.XZZ
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open Matrix

abbrev ExponentWord :=
  (List Unit × List Unit) × List Unit
abbrev EndpointTriple :=
  (ℚ × ℚ) × ℚ
abbrev XZZPhysicalSelectedCoefficientSumProgram.GridData :=
  List ExponentWord × List EndpointTriple
open XZZPhysicalSelectedCoefficientSumProgram
abbrev InterpolationData :=
  (GridData × GridData) × List ℚ
abbrev Q_xZZPhysicalSelectedCoefficientSumProgram := ratBitEncoding
abbrev QL_xZZPhysicalSelectedCoefficientSumProgram := listBitEncoding Q_xZZPhysicalSelectedCoefficientSumProgram
abbrev XZZPhysicalSelectedCoefficientSumProgram.Q3 := prodBitEncoding (prodBitEncoding Q_xZZPhysicalSelectedCoefficientSumProgram Q_xZZPhysicalSelectedCoefficientSumProgram) Q_xZZPhysicalSelectedCoefficientSumProgram
abbrev U_xZZPhysicalSelectedCoefficientSumProgram := listBitEncoding unitBitEncoding
abbrev XZZPhysicalSelectedCoefficientSumProgram.U3 := prodBitEncoding (prodBitEncoding U_xZZPhysicalSelectedCoefficientSumProgram U_xZZPhysicalSelectedCoefficientSumProgram) U_xZZPhysicalSelectedCoefficientSumProgram
abbrev XZZPhysicalSelectedCoefficientSumProgram.GridInput :=
  prodBitEncoding (listBitEncoding U3) (listBitEncoding Q3)
abbrev XZZPhysicalSelectedCoefficientSumProgram.InterpolationInput :=
  prodBitEncoding (prodBitEncoding GridInput GridInput) QL_xZZPhysicalSelectedCoefficientSumProgram

/-- Solve the rational two-grid system, gather every selected
coefficient by its source-paid index, and sum them exactly. -/
noncomputable def xzzPhysicalSelectedCoefficientSumProgram :
    Program (List ℕ × InterpolationData) ℚ
      (prodBitEncoding (listBitEncoding natBitEncoding)
        InterpolationInput) Q_xZZPhysicalSelectedCoefficientSumProgram :=
  rationalListSum.comp
    ((gatherFramedList Q_xZZPhysicalSelectedCoefficientSumProgram 0).comp
      ((swapProduct (listBitEncoding natBitEncoding) QL_xZZPhysicalSelectedCoefficientSumProgram).comp
        (xzzRationalTwoGridInterpolationProgram.mapSecond
          (listBitEncoding natBitEncoding))))

/-- The selected coefficient sum program sums the selected coefficients. -/
@[simp] theorem xzzPhysicalSelectedCoefficientSumProgram_run
    (data : InterpolationData) (indices : List ℕ) :
    xzzPhysicalSelectedCoefficientSumProgram.run
        (indices, data) =
      (indices.map fun index =>
        (xzzRationalTwoGridInterpolationProgram.run data)[index]?.getD 0).sum := by
  simp [xzzPhysicalSelectedCoefficientSumProgram]

end SymPlGH.Bridge
