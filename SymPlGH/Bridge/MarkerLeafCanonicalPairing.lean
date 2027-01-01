module

public import SymPlGH.Bridge.MarkerLeafPairingSchedule
public import SymPlGH.Bridge.PlaneNumericFacePhaseCorrect

/-!
# Canonical pairing under appended marker edges

For a unit-incidence public code, its canonical pairing uses the
physical edge-flip table. A marker schedule appends precisely that
same pair at each step, independently of its rotation choices.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.Matching

/-- The edge-flip table on a numbered set of edges. -/
def edgeFlipTable (edgeCount : ℕ) : List ℕ :=
  (List.range edgeCount).flatMap fun edge =>
    [2 * edge + 1, 2 * edge]

private theorem range_map_eq_ofFn
    {α : Type} (f : ℕ → α) (count : ℕ) :
    (List.range count).map f =
      List.ofFn (fun index : Fin count => f index.val) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [List.range_succ, List.map_append, ih, List.ofFn_succ']
      simp

/-- Numeric raw pairing depends only on the public edge count once
every edge has exactly one left-shore port. -/
theorem numericRawPairingTable_eq_edgeFlipTable
    (raw : RawCode)
    (hleft : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.left).count edge = 1) :
    numericRawPairingTable raw.toNumeric =
      edgeFlipTable raw.edgeCount := by
  unfold numericRawPairingTable edgeFlipTable
  rw [List.mapIdx_eq_ofFn, numericRawPortTable_length raw hleft]
  change (List.ofFn fun edge : Fin raw.edgeCount =>
      [2 * edge.val + 1, 2 * edge.val]).flatten =
    ((List.range raw.edgeCount).map fun edge =>
      [2 * edge + 1, 2 * edge]).flatten
  rw [range_map_eq_ofFn]

private theorem range_add (first second : ℕ) :
    List.range (first + second) =
      List.range first ++
        (List.range second).map (first + ·) := by
  induction second with
  | zero => simp
  | succ second ih =>
      rw [Nat.add_succ, List.range_succ, ih, List.range_succ]
      simp [List.map_append, List.append_assoc]

/-- Appending count edges adds their flips after the old table, with
the old physical dart numbers unchanged. -/
theorem edgeFlipTable_add (first count : ℕ) :
    edgeFlipTable (first + count) =
      edgeFlipTable first ++
        ((List.range count).flatMap fun index =>
          [2 * first + 2 * index + 1,
           2 * first + 2 * index]) := by
  rw [edgeFlipTable, range_add]
  simp [edgeFlipTable, List.flatMap_append, List.flatMap_map,
    Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The pairing table of a marker schedule agrees with the canonical
edge-flip table whenever the base pairing was canonical. -/
theorem markerLeafSchedule_pairing_eq_edgeFlipTable
    (schedule : MapCode.MarkerLeafSchedule)
    (base : MapCode) (count : ℕ)
    (hbase :
      (markerMapNumericTables base).2 =
        edgeFlipTable (base.dartCount / 2))
    (heven : base.dartCount = 2 * (base.dartCount / 2)) :
    (markerMapNumericTables (schedule.build count base)).2 =
      edgeFlipTable (base.dartCount / 2 + count) := by
  rw [markerLeafSchedule_pairingTable, hbase,
    edgeFlipTable_add]
  congr 1
  apply List.flatMap_congr
  intro index hindex
  have htwo : 2 * (base.dartCount / 2) = base.dartCount := by
    omega
  rw [htwo]

end SymPlGH.Bridge
