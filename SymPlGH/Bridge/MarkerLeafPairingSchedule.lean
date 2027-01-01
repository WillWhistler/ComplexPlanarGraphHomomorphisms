module

public import SymPlGH.Bridge.MarkerLeafNumericTables
public import SymPlGH.Problem.Planar.PlanarPottsPendantNumericTables

/-!
# Pairing table of a marker-leaf schedule

Every marker step appends one new edge in physical dart order. Its
pairing table is independent of the selected attachment corner.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Problem.Potts

/-- The attached marker preserves the old pairing and appends one
transposed pair, independently of its selected old dart. -/
theorem attached_marker_pairing_table
    (code : MapCode) (site : Fin code.dartCount) :
    (markerMapNumericTables (code.attachMarkerLeaf site)).2 =
      (markerMapNumericTables code).2 ++
        [code.dartCount + 1, code.dartCount] := by
  rw [markerLeaf_eq_pendantMapCode]
  exact appendedPairingTable_eq_append code

/-- The isolated marker has the same pairing-table update. -/
theorem isolated_marker_pairing_table
    (code : MapCode) :
    (markerMapNumericTables
      (code.disjointSum MapCode.markerEdgeMap)).2 =
      (markerMapNumericTables code).2 ++
        [code.dartCount + 1, code.dartCount] := by
  exact congrArg Prod.snd (isolated_marker_numeric_tables code)

/-- Pairing after any number of marker steps depends only on the
initial dart count and the number of appended edges. -/
theorem markerLeafSchedule_pairingTable
    (schedule : MapCode.MarkerLeafSchedule)
    (base : MapCode) (count : ℕ) :
    (markerMapNumericTables (schedule.build count base)).2 =
      (markerMapNumericTables base).2 ++
        ((List.range count).flatMap fun index =>
          [base.dartCount + 2 * index + 1,
           base.dartCount + 2 * index]) := by
  induction count with
  | zero =>
      simp [MapCode.MarkerLeafSchedule.build]
  | succ count ih =>
      have htail :
          (markerMapNumericTables base).2 ++
              ((List.range count).flatMap fun index =>
                [base.dartCount + 2 * index + 1,
                 base.dartCount + 2 * index]) ++
              [(schedule.build count base).dartCount + 1,
               (schedule.build count base).dartCount] =
            (markerMapNumericTables base).2 ++
              ((List.range (count + 1)).flatMap fun index =>
                [base.dartCount + 2 * index + 1,
                 base.dartCount + 2 * index]) := by
        rw [schedule.build_dartCount count base]
        simp [List.range_succ, List.flatMap_append,
          Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      simp only [MapCode.MarkerLeafSchedule.build]
      cases hsite : schedule count (schedule.build count base) with
      | none =>
          rw [isolated_marker_pairing_table, ih]
          exact htail
      | some site =>
          rw [attached_marker_pairing_table, ih]
          exact htail

end SymPlGH.Bridge
