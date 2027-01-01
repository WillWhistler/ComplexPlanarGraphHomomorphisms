module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76LeafSchedule

/-!
# Planar unary leaves at selected source edges

The mixed Cai–Fu source needs unary leaves only at exceptional
ternary occurrences. This schedule takes a fixed ordered list of old
edge IDs. Each listed edge receives one leaf at its old left dart;
all added darts are appended, so later listed sites retain their old
indices. Repeated edge IDs are allowed by the map surgery theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source

/-- One marker leaf for each listed old edge. The bounds test makes
the schedule total on arbitrary intermediate maps. -/
def caiFuSelectedLeafSchedule
    (base : RawCode) (selected : List (Fin base.edgeCount)) :
    MapCode.MarkerLeafSchedule :=
  fun index map =>
    if hindex : index < selected.length then
      if hsite : 2 * (selected[index]'hindex).val < map.dartCount then
        some ⟨2 * (selected[index]'hindex).val, hsite⟩
      else none
    else none

/-- At every scheduled step the old selected dart is present. Earlier
leaves only append new darts; they do not rename old ones. -/
theorem caiFuSelectedLeafSchedule_step
    (base : RawCode) (selected : List (Fin base.edgeCount))
    (baseMap : MapCode)
    (hcount : baseMap.dartCount = base.edgeCount * 2)
    (index : Fin selected.length) :
    ∃ dart,
      (caiFuSelectedLeafSchedule base selected) index.val
        ((caiFuSelectedLeafSchedule base selected).build
          index.val baseMap) = some dart ∧
      dart.val = 2 * (selected[index.val]).val := by
  have hsite : 2 * (selected[index.val]).val <
      ((caiFuSelectedLeafSchedule base selected).build
        index.val baseMap).dartCount := by
    have hbuilt := (caiFuSelectedLeafSchedule base selected
      ).build_dartCount index.val baseMap
    have hedge := (selected[index.val]).isLt
    omega
  refine ⟨⟨2 * (selected[index.val]).val, hsite⟩, ?_, rfl⟩
  simp [caiFuSelectedLeafSchedule, index.isLt, hsite]

/-- The attachment control word contains exactly the selected old
edge IDs in caller-provided order, each at its old left dart. -/
theorem caiFuSelectedLeafSchedule_controls
    (base : RawCode) (selected : List (Fin base.edgeCount))
    (baseMap : MapCode)
    (hcount : baseMap.dartCount = base.edgeCount * 2) :
    markerLeafScheduleControls (caiFuSelectedLeafSchedule base selected)
        baseMap selected.length =
      List.ofFn fun index : Fin selected.length =>
        (true, 2 * (selected[index.val]).val) := by
  rw [markerLeafScheduleControls_eq_ofFn]
  congr 1
  funext index
  obtain ⟨dart, hstep, hval⟩ :=
    caiFuSelectedLeafSchedule_step
      base selected baseMap hcount index
  rw [hstep]
  simp only [hval]

/-- Any finite selected-edge schedule preserves planarity of the
underlying incidence map. -/
theorem caiFuSelectedLeafSchedule_builtIsPlanar
    (base : RawCode) (selected : List (Fin base.edgeCount))
    (baseMap : MapCode) (hplane : baseMap.IsPlanar) :
    ((caiFuSelectedLeafSchedule base selected).build
      selected.length baseMap).IsPlanar :=
  (caiFuSelectedLeafSchedule base selected).build_isPlanar
    selected.length baseMap hplane

end SymPlGH.Bridge
