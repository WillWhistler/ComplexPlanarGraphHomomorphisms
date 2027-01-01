module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFourthDifferencePointFieldPacket
public import SymPlGH.Core.Finite.FiniteBooleanFourthDifferenceNetworkGauge
public import SymPlGH.Statement.FieldPowerProgram

/-!
# Source-paid degree gauge for a point field

Every incident edge endpoint contributes one copy of the source
quadratic gauge. The input supplies one unary marker per endpoint, so
a loop contributes two markers. The fixed palette supplies the point,
its base scalar, and the exact field value of the gauge at that point.
The program prints a point-field packet with scalar multiplied by that
gauge value to the marker-list length. Its affine pin rows and unit
q/B table are fixed, and the common-modulus scope may repeat IDs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open scoped Classical

abbrev N_presentedQuadraticFourthDifferencePointDegreePacket := natBitEncoding
abbrev U_presentedQuadraticFourthDifferencePointDegreePacket := unaryNatBitEncoding
abbrev LN_presentedQuadraticFourthDifferencePointDegreePacket := listBitEncoding N_presentedQuadraticFourthDifferencePointDegreePacket
abbrev PresentedQuadraticFourthDifferencePointDegreePacket.LU := listBitEncoding unitBitEncoding
open PresentedQuadraticFourthDifferencePointDegreePacket
abbrev Pair_presentedQuadraticFourthDifferencePointDegreePacket := prodBitEncoding N_presentedQuadraticFourthDifferencePointDegreePacket N_presentedQuadraticFourthDifferencePointDegreePacket
abbrev Row_presentedQuadraticFourthDifferencePointDegreePacket := prodBitEncoding (listBitEncoding Pair_presentedQuadraticFourthDifferencePointDegreePacket) N_presentedQuadraticFourthDifferencePointDegreePacket
abbrev Rows_presentedQuadraticFourthDifferencePointDegreePacket := listBitEncoding Row_presentedQuadraticFourthDifferencePointDegreePacket
noncomputable abbrev E_presentedQuadraticFourthDifferencePointDegreePacket {d : ℕ}
    (P : Presentation d) := P.bitEncoding
noncomputable abbrev EL_presentedQuadraticFourthDifferencePointDegreePacket {d : ℕ}
    (P : Presentation d) := listBitEncoding (E_presentedQuadraticFourthDifferencePointDegreePacket P)
noncomputable abbrev ELL_presentedQuadraticFourthDifferencePointDegreePacket {d : ℕ}
    (P : Presentation d) := listBitEncoding (EL_presentedQuadraticFourthDifferencePointDegreePacket P)

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- The paid source carries width, physical scope, and one marker
for every incident endpoint position. -/
noncomputable abbrev pointDegreeScopeEncoding :=
  prodBitEncoding U_presentedQuadraticFourthDifferencePointDegreePacket (prodBitEncoding LN_presentedQuadraticFourthDifferencePointDegreePacket LU)

/-- The fixed point field after one paid vertex-degree gauge. The
program uses the exact field-power marker machine; no binary degree
controls a potentially long output. -/
noncomputable def pointDegreeScopedPacketProgram
    {d : ℕ} (P : Presentation d)
    (point : G) (baseScalar pointGauge : P.K) :
    Program (ℕ × (List ℕ × List Unit))
      (FixedProductLocalQuadraticPacket P)
      pointDegreeScopeEncoding
      (fixedProductLocalQuadraticPacketEncoding P) := by
  let Input := pointDegreeScopeEncoding
  let width : Program _ ℕ Input U_presentedQuadraticFourthDifferencePointDegreePacket :=
    projectFirst U_presentedQuadraticFourthDifferencePointDegreePacket (prodBitEncoding LN_presentedQuadraticFourthDifferencePointDegreePacket LU)
  let data : Program _ (List ℕ × List Unit)
      Input (prodBitEncoding LN_presentedQuadraticFourthDifferencePointDegreePacket LU) :=
    projectSecond U_presentedQuadraticFourthDifferencePointDegreePacket (prodBitEncoding LN_presentedQuadraticFourthDifferencePointDegreePacket LU)
  let scope : Program _ (List ℕ) Input LN_presentedQuadraticFourthDifferencePointDegreePacket :=
    (projectFirst LN_presentedQuadraticFourthDifferencePointDegreePacket LU).comp data
  let markers : Program _ (List Unit) Input LU :=
    (projectSecond LN_presentedQuadraticFourthDifferencePointDegreePacket LU).comp data
  let gauge : Program _ P.K Input (E_presentedQuadraticFourthDifferencePointDegreePacket P) :=
    constant Input (E_presentedQuadraticFourthDifferencePointDegreePacket P) pointGauge
  let base : Program _ P.K Input (E_presentedQuadraticFourthDifferencePointDegreePacket P) :=
    constant Input (E_presentedQuadraticFourthDifferencePointDegreePacket P) baseScalar
  let power : Program _ P.K Input (E_presentedQuadraticFourthDifferencePointDegreePacket P) :=
    P.fieldPowerMarkersProgram.comp
      (gauge.fanout markers)
  let scalar : Program _ P.K Input (E_presentedQuadraticFourthDifferencePointDegreePacket P) :=
    P.multiplicationProgram.comp
      (base.fanout power)
  let rows : Program _
      (List FiniteNetworkCyclicSmith.NumericRow)
      Input Rows_presentedQuadraticFourthDifferencePointDegreePacket :=
    constant Input Rows_presentedQuadraticFourthDifferencePointDegreePacket
      (numericPointRows (C.stateRow point))
  let table : Program _
      (List P.K × List (List P.K))
      Input (prodBitEncoding (EL_presentedQuadraticFourthDifferencePointDegreePacket P) (ELL_presentedQuadraticFourthDifferencePointDegreePacket P)) :=
    constant Input
      (prodBitEncoding (EL_presentedQuadraticFourthDifferencePointDegreePacket P) (ELL_presentedQuadraticFourthDifferencePointDegreePacket P))
      ([], [])
  exact (fixedProductScopedLocalPacketProgram P).comp
    (width.fanout
      (scope.fanout (rows.fanout (scalar.fanout table))))

/-- The point degree packet program computes the point packet with the gauge raised to the degree. -/
@[simp] theorem pointDegreeScopedPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (point : G) (baseScalar pointGauge : P.K)
    (width : ℕ) (scope : List ℕ)
    (markers : List Unit) :
    (C.pointDegreeScopedPacketProgram P point baseScalar
      pointGauge).run (width, (scope, markers)) =
    (C.pointFieldScopedPacketProgram P point
      (baseScalar * pointGauge ^ markers.length)).run
        (width, scope) := by
  simp [pointDegreeScopedPacketProgram,
    pointFieldScopedPacketProgram,
    fixedPaletteScopedFieldPacketProgram]

end FixedAffineProductPresentation

end SymPlGH.Bridge
