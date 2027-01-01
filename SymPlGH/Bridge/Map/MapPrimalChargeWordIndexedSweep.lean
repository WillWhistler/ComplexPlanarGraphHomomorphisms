module

public import SymPlGH.Bridge.Map.MapPrimalChargeWord
public import SymPlGH.Bridge.Map.MapPrimalVertexChildOrder
public import SymPlGH.Core.Finite.FiniteGroupTreeChargeWord
public import SymPlGH.Core.Finite.FiniteGroupRootedGauge
public import SymPlGH.Bridge.Map.MapPrimalVertexNumericTour
public import SymPlGH.Bridge.Map.MapPrimalChildSelectedDart
public import SymPlGH.Source.Numeric.NumericPhysicalChargeDependencyProgram
public import SymPlGH.Source.Numeric.NumericChargeWordStepProgram
public import SymPlGH.Source.Numeric.NumericChargeWordRoundProgram
public import SymPlGH.Source.Numeric.NumericPhysicalChargeWordRowsProgram
public import SymPlGH.Bridge.Map.MapPrimalRootChargeProduct
public import SymPlGH.Core.Finite.FiniteGroupTreeChargeTriangular
public import SymPlGH.Bridge.Map.MapPrimalRootNumericScan
public import SymPlGH.Bridge.Map.MapNumericVertexOrbitIndicator
public import SymPlGH.Core.Finite.FiniteGroupTreeChargeIndexedTable
public import SymPlGH.Core.Finite.FiniteRootedTreeRankCompression
public import SymPlGH.Core.Finite.FiniteGroupTreeChargeWordIndexedTable

/-!
# Bounded indexed recovery of physical symbolic charge words

The abstract simultaneous word sweep starts with empty words. The
physical primal tree has a compressed rank bounded by the number of
vertices; the recovered words are independent of which admissible
rank witnesses termination. Hence one more than the public dart
count of mathematical rounds suffices for every canonical vertex.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core
open SymPlGH.Core.RankedRootedTree
open scoped Classical

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- Canonical numeric vertex identifiers as indices into the public
dart table. -/
def numericMapVertexDartIndex (code : MapCode)
    (vertex : NumericMapVertex code) : Fin code.dartCount :=
  ⟨vertex.val.val, by
    simpa only [MapCode.faceDualCode] using vertex.val.isLt⟩

/-- The vertex of the dart index of a vertex is that vertex. -/
@[simp] theorem numericMapVertexDartIndex_identifier
    (code : MapCode) (hwell : code.WellFormed)
    (vertex : NumericMapVertex code) :
    numericVertexBefore code hwell
      (numericMapVertexDartIndex code vertex) = vertex := by
  have hindex : numericMapVertexDartIndex code vertex =
      vertex.val := Fin.ext rfl
  rw [hindex]
  exact numericVertexBefore_identifier code hwell vertex

end SymPlGH.Bridge
