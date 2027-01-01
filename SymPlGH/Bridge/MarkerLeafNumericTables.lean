module

public import SymPlGH.Bridge.MarkerLeafPendantEquivalence
public import SymPlGH.Problem.Planar.PlanarPottsPendantNumericTables

/-!
# Numeric rotation and pairing tables for marker leaves

The attached marker uses the checked pendant table operation. An isolated
variable appends a separate two-dart edge with singleton rotations. Both
cases retain the original dart numbers and append the marker pair last.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Problem
open SymPlGH.Problem.Potts

/-- Complete numeric tables of a finite combinatorial map. -/
def markerMapNumericTables (code : MapCode) : List ℕ × List ℕ :=
  (List.ofFn fun dart : Fin code.dartCount => (code.rotation dart).val,
   List.ofFn fun dart : Fin code.dartCount => (code.pairing dart).val)

/-- A map with a fixed dart count is determined by its complete
numeric rotation and pairing tables. -/
theorem mapCode_eq_of_markerMapNumericTables
    (first second : MapCode)
    (hcount : first.dartCount = second.dartCount)
    (htables : markerMapNumericTables first =
      markerMapNumericTables second) :
    first = second := by
  cases first with
  | mk firstCount firstRotation firstPairing =>
    cases second with
    | mk secondCount secondRotation secondPairing =>
      cases hcount
      have hrotation :
          firstRotation = secondRotation := by
        funext dart
        apply Fin.ext
        exact congrFun (List.ofFn_inj.mp
          (congrArg Prod.fst htables)) dart
      have hpairing :
          firstPairing = secondPairing := by
        funext dart
        apply Fin.ext
        exact congrFun (List.ofFn_inj.mp
          (congrArg Prod.snd htables)) dart
      cases hrotation
      cases hpairing
      rfl

/-- At an old dart, the attached marker is exactly the costed Potts
pendant-table update on the same numeric input. -/
theorem attached_marker_numeric_tables
    (code : MapCode) (hwell : code.WellFormed)
    (site : Fin code.dartCount) :
    markerMapNumericTables (code.attachMarkerLeaf site) =
      pendantNumericTables site.val (markerMapNumericTables code) := by
  rw [markerLeaf_eq_pendantMapCode]
  apply Prod.ext
  · simpa [markerMapNumericTables, pendantNumericTables] using
      (pendantRotationTable_eq_set_append code hwell site)
  · simpa [markerMapNumericTables, pendantNumericTables] using
      (appendedPairingTable_eq_append code)

/-- An isolated marker appends two singleton rotation vertices and one
new paired edge, in the same numbering used by attached markers. -/
theorem isolated_marker_numeric_tables (code : MapCode) :
    markerMapNumericTables (code.disjointSum MapCode.markerEdgeMap) =
      ((markerMapNumericTables code).1 ++
        [code.dartCount, code.dartCount + 1],
       (markerMapNumericTables code).2 ++
        [code.dartCount + 1, code.dartCount]) := by
  apply Prod.ext
  · change List.ofFn (fun dart : Fin (code.dartCount +
        MapCode.markerEdgeMap.dartCount) =>
        ((code.disjointSum MapCode.markerEdgeMap).rotation dart).val) =
        List.ofFn (fun dart : Fin code.dartCount =>
          (code.rotation dart).val) ++
          [code.dartCount, code.dartCount + 1]
    rw [List.ofFn_add]
    congr 1
    · apply List.ext_getElem
      · simp [MapCode.markerEdgeMap]
      · intro index hleft hright
        have hindex : index < code.dartCount := by simpa using hleft
        simp only [List.getElem_ofFn]
        have hcast :
            (Fin.castLE (by omega)
              (⟨index, hindex⟩ : Fin code.dartCount) :
                Fin (code.dartCount + MapCode.markerEdgeMap.dartCount)) =
            finSumFinEquiv (Sum.inl
              (⟨index, hindex⟩ : Fin code.dartCount)) :=
          Fin.ext rfl
        rw [hcast, code.disjointSum_rotation_left]
        rfl
    · apply List.ext_getElem
      · simp [MapCode.markerEdgeMap]
      · intro index hleft hright
        have hindex : index < 2 := by
          simpa [MapCode.markerEdgeMap] using hleft
        interval_cases index
        · change ((code.disjointSum MapCode.markerEdgeMap).rotation
            (finSumFinEquiv
              (Sum.inr (⟨0, by decide⟩ : Fin MapCode.markerEdgeMap.dartCount)))).val =
                code.dartCount
          rw [code.disjointSum_rotation_right]
          rfl
        · change ((code.disjointSum MapCode.markerEdgeMap).rotation
            (finSumFinEquiv
              (Sum.inr (⟨1, by decide⟩ : Fin MapCode.markerEdgeMap.dartCount)))).val =
                code.dartCount + 1
          rw [code.disjointSum_rotation_right]
          rfl
  · change List.ofFn (fun dart : Fin (code.dartCount +
        MapCode.markerEdgeMap.dartCount) =>
        ((code.disjointSum MapCode.markerEdgeMap).pairing dart).val) =
        List.ofFn (fun dart : Fin code.dartCount =>
          (code.pairing dart).val) ++
          [code.dartCount + 1, code.dartCount]
    rw [List.ofFn_add]
    congr 1
    · apply List.ext_getElem
      · simp [MapCode.markerEdgeMap]
      · intro index hleft hright
        have hindex : index < code.dartCount := by simpa using hleft
        simp only [List.getElem_ofFn]
        have hcast :
            (Fin.castLE (by omega)
              (⟨index, hindex⟩ : Fin code.dartCount) :
                Fin (code.dartCount + MapCode.markerEdgeMap.dartCount)) =
            finSumFinEquiv (Sum.inl
              (⟨index, hindex⟩ : Fin code.dartCount)) :=
          Fin.ext rfl
        rw [hcast, code.disjointSum_pairing_left]
        rfl
    · apply List.ext_getElem
      · simp [MapCode.markerEdgeMap]
      · intro index hleft hright
        have hindex : index < 2 := by
          simpa [MapCode.markerEdgeMap] using hleft
        interval_cases index
        · change ((code.disjointSum MapCode.markerEdgeMap).pairing
            (finSumFinEquiv
              (Sum.inr (⟨0, by decide⟩ : Fin MapCode.markerEdgeMap.dartCount)))).val =
                code.dartCount + 1
          rw [code.disjointSum_pairing_right]
          rfl
        · change ((code.disjointSum MapCode.markerEdgeMap).pairing
            (finSumFinEquiv
              (Sum.inr (⟨1, by decide⟩ : Fin MapCode.markerEdgeMap.dartCount)))).val =
                code.dartCount
          rw [code.disjointSum_pairing_right]
          rfl

end SymPlGH.Bridge
