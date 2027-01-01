module

public import SymPlGH.Bridge.Rational.RationalNormalizedPhysicalWitnessProgram
public import SymPlGH.Bridge.Rational.RationalNormalizedPhysicalSupportDecision
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow

/-!
# Source-paid shifted-coordinate witness table

For each physical column marker, one standard-TM2 query prints the
canonical source-relative shifted RHS and runs the normalized witness
program on that shifted system. An indexed retained-row traversal
collects the optional witness outputs in marker order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev Q_rationalNormalizedPhysicalShiftedWitnessTableProgram := ratBitEncoding
abbrev QL_rationalNormalizedPhysicalShiftedWitnessTableProgram := listBitEncoding Q_rationalNormalizedPhysicalShiftedWitnessTableProgram
abbrev QLL_rationalNormalizedPhysicalShiftedWitnessTableProgram := listBitEncoding QL_rationalNormalizedPhysicalShiftedWitnessTableProgram
abbrev UL_rationalNormalizedPhysicalShiftedWitnessTableProgram := listBitEncoding unitBitEncoding
abbrev N_rationalNormalizedPhysicalShiftedWitnessTableProgram := natBitEncoding
abbrev System_rationalNormalizedPhysicalShiftedWitnessTableProgram := prodBitEncoding QLL_rationalNormalizedPhysicalShiftedWitnessTableProgram QL_rationalNormalizedPhysicalShiftedWitnessTableProgram
abbrev Raw_rationalNormalizedPhysicalShiftedWitnessTableProgram := prodBitEncoding System_rationalNormalizedPhysicalShiftedWitnessTableProgram UL_rationalNormalizedPhysicalShiftedWitnessTableProgram
abbrev RationalNormalizedPhysicalShiftedWitnessTableProgram.QueryInput := prodBitEncoding Raw_rationalNormalizedPhysicalShiftedWitnessTableProgram N_rationalNormalizedPhysicalShiftedWitnessTableProgram
open RationalNormalizedPhysicalShiftedWitnessTableProgram
abbrev RationalNormalizedPhysicalShiftedWitnessTableProgram.IndexedMarker := prodBitEncoding N_rationalNormalizedPhysicalShiftedWitnessTableProgram unitBitEncoding
abbrev RationalNormalizedPhysicalShiftedWitnessTableProgram.ClientInput := prodBitEncoding Raw_rationalNormalizedPhysicalShiftedWitnessTableProgram IndexedMarker
abbrev RationalNormalizedPhysicalShiftedWitnessTableProgram.OptionalVector := optionBitEncoding QL_rationalNormalizedPhysicalShiftedWitnessTableProgram
abbrev Output_rationalNormalizedPhysicalShiftedWitnessTableProgram := listBitEncoding OptionalVector

/-- One coordinate query from the complete physical source and an
explicit binary selected-column index. -/
noncomputable def rationalNormalizedPhysicalShiftedWitnessQueryProgram :
    Program ((((List (List ℚ) × List ℚ) × List Unit) × ℕ))
      (Option (List ℚ)) QueryInput OptionalVector := by
  let raw := projectFirst Raw_rationalNormalizedPhysicalShiftedWitnessTableProgram N_rationalNormalizedPhysicalShiftedWitnessTableProgram
  let index := projectSecond Raw_rationalNormalizedPhysicalShiftedWitnessTableProgram N_rationalNormalizedPhysicalShiftedWitnessTableProgram
  let system := (projectFirst System_rationalNormalizedPhysicalShiftedWitnessTableProgram UL_rationalNormalizedPhysicalShiftedWitnessTableProgram).comp raw
  let markers := (projectSecond System_rationalNormalizedPhysicalShiftedWitnessTableProgram UL_rationalNormalizedPhysicalShiftedWitnessTableProgram).comp raw
  let emptyRows := constant QueryInput QLL_rationalNormalizedPhysicalShiftedWitnessTableProgram []
  let delta := rationalNormalizedJoinedGapProgram.comp
    (system.fanout (emptyRows.fanout markers))
  let shifted := rationalNormalizedCoordinateShiftProgram.comp
    (system.fanout (index.fanout delta))
  exact rationalNormalizedPhysicalWitnessProgram.comp
    (shifted.fanout markers)

/-- The shifted witness query program computes one witness. -/
@[simp] theorem rationalNormalizedPhysicalShiftedWitnessQueryProgram_run
    (rows : List (List ℚ)) (rhs : List ℚ)
    (markers : List Unit) (index : ℕ) :
    rationalNormalizedPhysicalShiftedWitnessQueryProgram.run
      (((rows, rhs), markers), index) =
      rationalNormalizedPhysicalWitnessProgram.run
        (rationalNormalizedCoordinateShiftProgram.run
          ((rows, rhs), (index,
            rationalNormalizedJoinedGapProgram.run
              ((rows, rhs), ([], markers)))),
          markers) := by
  simp [rationalNormalizedPhysicalShiftedWitnessQueryProgram]

/-- Discard a unit marker while retaining its physical index for the
query; the full raw system is supplied unchanged to every call. -/
noncomputable def rationalNormalizedPhysicalShiftedWitnessMarkerProgram :
    Program ((((List (List ℚ) × List ℚ) × List Unit) ×
      (ℕ × Unit))) (Option (List ℚ))
      ClientInput OptionalVector := by
  let raw := projectFirst Raw_rationalNormalizedPhysicalShiftedWitnessTableProgram IndexedMarker
  let indexed := projectSecond Raw_rationalNormalizedPhysicalShiftedWitnessTableProgram IndexedMarker
  let index := (projectFirst N_rationalNormalizedPhysicalShiftedWitnessTableProgram unitBitEncoding).comp indexed
  exact rationalNormalizedPhysicalShiftedWitnessQueryProgram.comp
    (raw.fanout index)

/-- The shifted witness marker program computes the shifted witness at an index. -/
@[simp] theorem rationalNormalizedPhysicalShiftedWitnessMarkerProgram_run
    (rows : List (List ℚ)) (rhs : List ℚ)
    (markers : List Unit) (index : ℕ) (marker : Unit) :
    rationalNormalizedPhysicalShiftedWitnessMarkerProgram.run
      (((rows, rhs), markers), (index, marker)) =
        rationalNormalizedPhysicalShiftedWitnessQueryProgram.run
          (((rows, rhs), markers), index) := by
  simp [rationalNormalizedPhysicalShiftedWitnessMarkerProgram]

/-- Query each physically marked coordinate in order and collect one
optional shifted-system witness per marker. -/
noncomputable def rationalNormalizedPhysicalShiftedWitnessTableProgram :
    Program ((List (List ℚ) × List ℚ) × List Unit)
      (List (Option (List ℚ))) Raw_rationalNormalizedPhysicalShiftedWitnessTableProgram Output_rationalNormalizedPhysicalShiftedWitnessTableProgram := by
  let markers := projectSecond System_rationalNormalizedPhysicalShiftedWitnessTableProgram UL_rationalNormalizedPhysicalShiftedWitnessTableProgram
  exact (indexedRetainedWordRow
    rationalNormalizedPhysicalShiftedWitnessMarkerProgram).comp
      ((Program.identity Raw_rationalNormalizedPhysicalShiftedWitnessTableProgram).fanout markers)

/-- The shifted witness table program computes the witness table. -/
@[simp] theorem rationalNormalizedPhysicalShiftedWitnessTableProgram_run
    (rows : List (List ℚ)) (rhs : List ℚ)
    (markers : List Unit) :
    rationalNormalizedPhysicalShiftedWitnessTableProgram.run
      ((rows, rhs), markers) =
      markers.mapIdx fun index _ =>
        rationalNormalizedPhysicalShiftedWitnessQueryProgram.run
          (((rows, rhs), markers), index) := by
  simp [rationalNormalizedPhysicalShiftedWitnessTableProgram]

end SymPlGH.Bridge
