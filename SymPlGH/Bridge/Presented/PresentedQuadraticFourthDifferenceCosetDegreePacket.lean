module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFourthDifferenceGraphDegreeMarkers
public import SymPlGH.Bridge.Presented.PresentedQuadraticFourthDifferenceConstantFieldPacket
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Paid degree gauge on a fixed coset-field table

A fixed local field supplies affine support rows, scalar, unary
phases and polarization cells. A fixed full-support gauge supplies
its own scalar and q/B entries. At runtime an endpoint-marker row
pays for exponentiating every gauge entry to the vertex degree.
The two tables are multiplied pointwise, then the paid
scope printer places the resulting local packet into global
coordinates. Correctness of either fixed source table on its
support is a separate source certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith
open scoped Classical

abbrev N_presentedQuadraticFourthDifferenceCosetDegreePacket := natBitEncoding
abbrev U_presentedQuadraticFourthDifferenceCosetDegreePacket := unaryNatBitEncoding
abbrev LN_presentedQuadraticFourthDifferenceCosetDegreePacket := listBitEncoding N_presentedQuadraticFourthDifferenceCosetDegreePacket
abbrev PresentedQuadraticFourthDifferenceCosetDegreePacket.LU := listBitEncoding unitBitEncoding
open PresentedQuadraticFourthDifferenceCosetDegreePacket
abbrev Pair_presentedQuadraticFourthDifferenceCosetDegreePacket := prodBitEncoding N_presentedQuadraticFourthDifferenceCosetDegreePacket N_presentedQuadraticFourthDifferenceCosetDegreePacket
abbrev Row_presentedQuadraticFourthDifferenceCosetDegreePacket := prodBitEncoding (listBitEncoding Pair_presentedQuadraticFourthDifferenceCosetDegreePacket) N_presentedQuadraticFourthDifferenceCosetDegreePacket
abbrev Rows_presentedQuadraticFourthDifferenceCosetDegreePacket := listBitEncoding Row_presentedQuadraticFourthDifferenceCosetDegreePacket
noncomputable abbrev E_presentedQuadraticFourthDifferenceCosetDegreePacket {d : ℕ}
    (P : Presentation d) := P.bitEncoding
noncomputable abbrev PresentedQuadraticFourthDifferenceCosetDegreePacket.EE {d : ℕ}
    (P : Presentation d) := prodBitEncoding (E_presentedQuadraticFourthDifferenceCosetDegreePacket P) (E_presentedQuadraticFourthDifferenceCosetDegreePacket P)
noncomputable abbrev LEE {d : ℕ}
    (P : Presentation d) := listBitEncoding (EE P)
noncomputable abbrev LLEE {d : ℕ}
    (P : Presentation d) := listBitEncoding (LEE P)
noncomputable abbrev EL_presentedQuadraticFourthDifferenceCosetDegreePacket {d : ℕ}
    (P : Presentation d) := listBitEncoding (E_presentedQuadraticFourthDifferenceCosetDegreePacket P)
noncomputable abbrev ELL_presentedQuadraticFourthDifferenceCosetDegreePacket {d : ℕ}
    (P : Presentation d) := listBitEncoding (EL_presentedQuadraticFourthDifferenceCosetDegreePacket P)

/-- One field cell after the paid degree-many gauge power. -/
noncomputable def fieldDegreeGaugeCellProgram
    {d : ℕ} (P : Presentation d) :
    Program (List Unit × (P.K × P.K)) P.K
      (prodBitEncoding LU (EE P)) (E_presentedQuadraticFourthDifferenceCosetDegreePacket P) := by
  let Input := prodBitEncoding LU (EE P)
  let markers : Program _ (List Unit) Input LU :=
    projectFirst LU (EE P)
  let cells : Program _ (P.K × P.K) Input (EE P) :=
    projectSecond LU (EE P)
  let base : Program _ P.K Input (E_presentedQuadraticFourthDifferenceCosetDegreePacket P) :=
    (projectFirst (E_presentedQuadraticFourthDifferenceCosetDegreePacket P) (E_presentedQuadraticFourthDifferenceCosetDegreePacket P)).comp cells
  let gauge : Program _ P.K Input (E_presentedQuadraticFourthDifferenceCosetDegreePacket P) :=
    (projectSecond (E_presentedQuadraticFourthDifferenceCosetDegreePacket P) (E_presentedQuadraticFourthDifferenceCosetDegreePacket P)).comp cells
  let power : Program _ P.K Input (E_presentedQuadraticFourthDifferenceCosetDegreePacket P) :=
    P.fieldPowerMarkersProgram.comp
      (gauge.fanout markers)
  exact P.multiplicationProgram.comp
    (base.fanout power)

/-- The gauge cell program multiplies the base by the gauge to the number of markers. -/
@[simp] theorem fieldDegreeGaugeCellProgram_run
    {d : ℕ} (P : Presentation d)
    (markers : List Unit) (base gauge : P.K) :
    (fieldDegreeGaugeCellProgram P).run
        (markers, (base, gauge)) =
      base * gauge ^ markers.length := by
  simp [fieldDegreeGaugeCellProgram]

/-- The framed row version retains one marker word across every
fixed palette cell. -/
noncomputable def fieldDegreeGaugeRowProgram
    {d : ℕ} (P : Presentation d) :
    Program (List Unit × List (P.K × P.K))
      (List P.K)
      (prodBitEncoding LU (LEE P)) (EL_presentedQuadraticFourthDifferenceCosetDegreePacket P) :=
  retainedWordRow (fieldDegreeGaugeCellProgram P)

/-- The gauge row program applies the gauge cell program to each cell. -/
@[simp] theorem fieldDegreeGaugeRowProgram_run
    {d : ℕ} (P : Presentation d)
    (markers : List Unit) (cells : List (P.K × P.K)) :
    (fieldDegreeGaugeRowProgram P).run (markers, cells) =
      cells.map fun pair =>
        pair.1 * pair.2 ^ markers.length := by
  simp [fieldDegreeGaugeRowProgram]

/-- A second retained scan handles every polarization row. -/
noncomputable def fieldDegreeGaugeRowsProgram
    {d : ℕ} (P : Presentation d) :
    Program (List Unit × List (List (P.K × P.K)))
      (List (List P.K))
      (prodBitEncoding LU (LLEE P)) (ELL_presentedQuadraticFourthDifferenceCosetDegreePacket P) :=
  retainedWordRow (fieldDegreeGaugeRowProgram P)

/-- The gauge rows program applies the gauge cell program to each cell of each row. -/
@[simp] theorem fieldDegreeGaugeRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (markers : List Unit)
    (rows : List (List (P.K × P.K))) :
    (fieldDegreeGaugeRowsProgram P).run (markers, rows) =
      rows.map fun row =>
        row.map fun pair =>
          pair.1 * pair.2 ^ markers.length := by
  simp [fieldDegreeGaugeRowsProgram]

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- The local affine rows are unchanged. Both fixed q/B tables are
zipped in their physical port order and updated by a marker-paid
degree power. Any table-shape obligations stay with the source. -/
noncomputable def cosetDegreeScopedPacketProgram
    (_C : FixedAffineProductPresentation G)
    {d : ℕ} (P : Presentation d)
    (rows : List FiniteNetworkCyclicSmith.NumericRow)
    (baseScalar gaugeScalar : P.K)
    (basePhases gaugePhases : List P.K)
    (basePolar gaugePolar : List (List P.K)) :
    Program (ℕ × (List ℕ × List Unit))
      (FixedProductLocalQuadraticPacket P)
      (prodBitEncoding U_presentedQuadraticFourthDifferenceCosetDegreePacket (prodBitEncoding LN_presentedQuadraticFourthDifferenceCosetDegreePacket LU))
      (fixedProductLocalQuadraticPacketEncoding P) := by
  let Input := prodBitEncoding U_presentedQuadraticFourthDifferenceCosetDegreePacket (prodBitEncoding LN_presentedQuadraticFourthDifferenceCosetDegreePacket LU)
  let data : Program _ (List ℕ × List Unit)
      Input (prodBitEncoding LN_presentedQuadraticFourthDifferenceCosetDegreePacket LU) :=
    projectSecond U_presentedQuadraticFourthDifferenceCosetDegreePacket (prodBitEncoding LN_presentedQuadraticFourthDifferenceCosetDegreePacket LU)
  let markers : Program _ (List Unit) Input LU :=
    (projectSecond LN_presentedQuadraticFourthDifferenceCosetDegreePacket LU).comp data
  let baseGauge : Program _ (P.K × P.K) Input (EE P) :=
    constant Input (EE P) (baseScalar, gaugeScalar)
  let scalar : Program _ P.K Input (E_presentedQuadraticFourthDifferenceCosetDegreePacket P) :=
    (fieldDegreeGaugeCellProgram P).comp
      (markers.fanout baseGauge)
  let pairedPhases : Program _ (List (P.K × P.K))
      Input (LEE P) :=
    constant Input (LEE P) (basePhases.zip gaugePhases)
  let phases : Program _ (List P.K) Input (EL_presentedQuadraticFourthDifferenceCosetDegreePacket P) :=
    (fieldDegreeGaugeRowProgram P).comp
      (markers.fanout pairedPhases)
  let pairedPolar : Program _ (List (List (P.K × P.K)))
      Input (LLEE P) :=
    constant Input (LLEE P)
      (List.zipWith List.zip basePolar gaugePolar)
  let polar : Program _ (List (List P.K)) Input (ELL_presentedQuadraticFourthDifferenceCosetDegreePacket P) :=
    (fieldDegreeGaugeRowsProgram P).comp
      (markers.fanout pairedPolar)
  let width : Program _ ℕ Input U_presentedQuadraticFourthDifferenceCosetDegreePacket :=
    projectFirst U_presentedQuadraticFourthDifferenceCosetDegreePacket (prodBitEncoding LN_presentedQuadraticFourthDifferenceCosetDegreePacket LU)
  let scope : Program _ (List ℕ) Input LN_presentedQuadraticFourthDifferenceCosetDegreePacket :=
    (projectFirst LN_presentedQuadraticFourthDifferenceCosetDegreePacket LU).comp data
  let localRows : Program _
      (List FiniteNetworkCyclicSmith.NumericRow)
      Input Rows_presentedQuadraticFourthDifferenceCosetDegreePacket :=
    constant Input Rows_presentedQuadraticFourthDifferenceCosetDegreePacket rows
  let source := width.fanout
    (scope.fanout
      (localRows.fanout
        (scalar.fanout (phases.fanout polar))))
  exact (fixedProductScopedLocalPacketProgram P).comp source

/-- The coset degree packet program runs the scoped local packet program on the base scalar, phases
    and polar entries, each multiplied by the matching gauge entry raised to the number of markers. -/
@[simp] theorem cosetDegreeScopedPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (rows : List FiniteNetworkCyclicSmith.NumericRow)
    (baseScalar gaugeScalar : P.K)
    (basePhases gaugePhases : List P.K)
    (basePolar gaugePolar : List (List P.K))
    (width : ℕ) (scope : List ℕ)
    (markers : List Unit) :
    (C.cosetDegreeScopedPacketProgram P rows
      baseScalar gaugeScalar basePhases gaugePhases
      basePolar gaugePolar).run
        (width, (scope, markers)) =
    (fixedProductScopedLocalPacketProgram P).run
      (width, (scope, (rows,
        (baseScalar * gaugeScalar ^ markers.length,
          ((basePhases.zip gaugePhases).map fun pair =>
              pair.1 * pair.2 ^ markers.length,
            (List.zipWith List.zip basePolar gaugePolar).map
              fun row => row.map fun pair =>
                pair.1 * pair.2 ^ markers.length))))) := by
  simp [cosetDegreeScopedPacketProgram]

end FixedAffineProductPresentation

end SymPlGH.Bridge
