module

public import SymPlGH.Problem.Numbered.NumberedCheckerboardMask
public import SymPlGH.Problem.Selected.SelectedCheckerboardProgram
public import SymPlGH.Problem.ComputedRotationTableProgram
public import SymPlGH.Problem.BlackFace.BlackFacePublicCheckerboard
public import SymPlGH.Problem.Numbered.NumberedPublicOddRouting
public import SymPlGH.Source.ShapeFlagNumbering
public import SymPlGH.Diagram.CodeClosedPairingDartEquiv
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import SymPlGH.Source.Fixed.FixedPairingChordSwitchMeasure
public import SymPlGH.Source.ShapeOddBoundaryNumbering
public import SymPlGH.Source.Fixed.FixedPairingBoundedCurveRouting
public import SymPlGH.Source.ShapeOddBoundaryComponentRead
public import SymPlGH.Algorithm.Pfaffian.FiniteGraphParity
public import SymPlGH.Source.Fixed.FixedPairingChordAddress
public import SymPlGH.Source.OrderedChordRegionSelection
public import SymPlGH.Source.Fixed.FixedPairingCurveComponents
public import SymPlGH.Source.CyclicPortShift
public import SymPlGH.Source.Fixed.FixedPairingChordSwitchCriterion
public import SymPlGH.Source.Fixed.FixedPairingCurveConnectedEnds
public import SymPlGH.Source.ShapeOddBoundaryExpansion
public import SymPlGH.Source.Fixed.FixedPairingCurveQuotient
public import SymPlGH.Source.FinitePairing
public import SymPlGH.Source.Numeric.NumericCurveClosedMaskProgram

/-!
# Compute the component mask and its public selected checkerboard

The previously routed physical curve tells whether an original dart's
component has an odd vertex. Read this test on the original map's
numbering and solve the selected checkerboard on the same tables.
-/

@[expose] public section

noncomputable section

namespace PlanarCounting.Statement

open SymPlGH SymPlGH.Source SymPlGH.Source.FixedPortPairing SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Medial
open PlanarHom.MultiGraph.IncidenceOrdering
open PlanarHom.PlanarityParitySolver (Assignment)

abbrev NumberedSelectedCheckerboardProgram.Public := SymPlGH.GHStatement.publicInputBits.toFinEncoding
open NumberedSelectedCheckerboardProgram
private abbrev N := natBitEncoding
private abbrev LN := listBitEncoding N
private abbrev LLN := listBitEncoding LN
private abbrev LB := listBitEncoding boolBitEncoding

/-- Print the original face map with its fixed public dart numbering. -/
def publicNumberedFaceMapTablesProgram :
    Program PlaneGraphInput (List ℕ × List ℕ) Public checkerboardMapBits :=
  arithmeticTablesProgram.comp (SymPlGH.GHStatement.publicMixedCode_fp.toLocalProgram _ (fun _ => rfl))

/-- The face map tables program returns the checkerboard tables of the computed map. -/
theorem publicNumberedFaceMapTablesProgram_exact (input : PlaneGraphInput) (valid : input.val.Valid) :
    publicNumberedFaceMapTablesProgram.run input = numericCheckerboardTables (input.val.computedMap valid) := by
  change arithmeticTablesProgram.run input.val.toPlanarHomMixedCode = _
  exact arithmeticTablesProgram_run_map input.val.toPlanarHomMixedCode
    (input.val.toPlanarHomMixedCode_valid valid)

end PlanarCounting.Statement
