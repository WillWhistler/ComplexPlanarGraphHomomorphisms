module

public import SymPlGH.Bridge.Challenge.ChallengeContourRowsRotation
public import SymPlGH.Bridge.RotationContourEulerSystem
public import SymPlGH.Source.Map.MapInvariantComponentPlanarity
public import PlanarHom.PlanarityLRFacePermutation

/-!
# Typed rotation rows of an encoded bipartite incidence map

The native left-shore dart has bit `false`. The typed multigraph uses
the left shore as the target, so the two dart conventions agree without
renumbering any incidence. Every listed row is kept, including isolates.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Source SymPlGH.Source.Permutation
open PlanarHom.PlanarityLRRealization

variable (code : RawCode)
variable (leftCount : ∀ edge : Fin code.edgeCount, (sidePorts code.left).count edge = 1)
variable (rightCount : ∀ edge : Fin code.edgeCount, (sidePorts code.right).count edge = 1)

/-- The abstract graph of a complete incidence code. -/
def rawIncidenceMultiGraph :
    PlanarHom.MultiGraph (Fin code.left.length ⊕ Fin code.right.length) (Fin code.edgeCount) where
  src edge := .inr ((sidePortEquiv code.right rightCount).symm edge).1
  dst edge := .inl ((sidePortEquiv code.left leftCount).symm edge).1

def rawIncidenceRow (vertex : Fin code.left.length ⊕ Fin code.right.length) :
    List (Dart code) :=
  match vertex with
  | .inl index => (code.left.get index).ports.map (fun edge => (edge, false))
  | .inr index => (code.right.get index).ports.map (fun edge => (edge, true))

theorem rawIncidenceRow_mem_contour
    (vertex : Fin code.left.length ⊕ Fin code.right.length) :
    rawIncidenceRow code vertex ∈ rawContourRows code := by
  cases vertex with
  | inl row =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.get_mem _ row, rfl⟩)
  | inr row =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.get_mem _ row, rfl⟩)

/-- An edge occurs in row `i` exactly when its side port belongs to row `i`. -/
theorem mem_incidenceRow_iff_inverse_edge {e : ℕ}
    (rows : List (Row e)) (count : ∀ edge, (sidePorts rows).count edge = 1)
    (i : Fin rows.length) (edge : Fin e) :
    edge ∈ (rows.get i).ports ↔ ((sidePortEquiv rows count).symm edge).1 = i := by
  constructor
  · intro member
    obtain ⟨slot, read⟩ := List.mem_iff_get.mp member
    have atPort : sidePortEquiv rows count ⟨i, slot⟩ = edge := read
    rw [← atPort, Equiv.symm_apply_apply]
  · intro idx
    let port := (sidePortEquiv rows count).symm edge
    have atPort : edgeAt rows port = edge := (sidePortEquiv rows count).apply_symm_apply edge
    have member : edge ∈ (rows.get port.1).ports := by
      rw [← atPort]
      exact List.get_mem _ port.2
    exact idx ▸ member

/-- The exact stored port words are rotation rows of the typed
multigraph on its original numbered edges and vertices. -/
def rawIncidenceRotationRows :
    RotationRows (rawIncidenceMultiGraph code leftCount rightCount) where
  row := rawIncidenceRow code
  nodup vertex := (List.nodup_flatten.mp
    (rawContourRows_nodup code leftCount rightCount)).1 _ (rawIncidenceRow_mem_contour code vertex)
  mem := by
    intro vertex dart
    rcases dart with ⟨edge, side⟩
    cases vertex <;> cases side
    · rename_i row
      change (edge, false) ∈ (code.left.get row).ports.map
        (fun e => (e, false)) ↔
        Sum.inl ((sidePortEquiv code.left leftCount).symm edge).1 =
          (Sum.inl row : Fin code.left.length ⊕ Fin code.right.length)
      simpa [List.mem_map] using mem_incidenceRow_iff_inverse_edge code.left leftCount row edge
    · simp [rawIncidenceRow, rawIncidenceMultiGraph, PlanarHom.MultiGraph.dartPair]
    · simp [rawIncidenceRow, rawIncidenceMultiGraph, PlanarHom.MultiGraph.dartPair]
    · rename_i row
      change (edge, true) ∈ (code.right.get row).ports.map
        (fun e => (e, true)) ↔
        Sum.inr ((sidePortEquiv code.right rightCount).symm edge).1 =
          (Sum.inr row : Fin code.left.length ⊕ Fin code.right.length)
      simpa [List.mem_map] using mem_incidenceRow_iff_inverse_edge code.right rightCount row edge

private theorem rawContourRow_exists_vertex
    (word : List (Dart code)) (member : word ∈ rawContourRows code) :
    ∃ vertex, word = rawIncidenceRow code vertex := by
  rcases List.mem_append.mp member with left | right
  · obtain ⟨row, original, rfl⟩ := List.mem_map.mp left
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp original
    exact ⟨.inl i, rfl⟩
  · obtain ⟨row, original, rfl⟩ := List.mem_map.mp right
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp original
    exact ⟨.inr i, rfl⟩

/-- The typed rows give the canonical native permutation, including its
literal port order at every vertex. -/
theorem rawIncidenceRotationRows_rotation :
    (rawIncidenceRotationRows code leftCount rightCount).rotation =
      canonicalRotation code leftCount rightCount := by
  classical
  let rows := rawIncidenceRotationRows code leftCount rightCount
  rw [canonicalRotation_eq_rawContourRows code leftCount rightCount]
  apply eq_contourRowsRotation_of_apply_eq rows.rotation
    (rawContourRows_nodup code leftCount rightCount) (rawContourRows_full code leftCount rightCount)
  intro word member dart inside
  obtain ⟨vertex, rfl⟩ := rawContourRow_exists_vertex code word member
  have host := (rows.mem vertex dart).mp inside
  rw [RotationRows.rotation_apply, host]
  rfl


/-- The original vertex rotation and edge reversal are both expressed
on the literal typed incidence darts. -/
def rawIncidencePermutationSystem : PermutationSystem (Dart code) where
  left := (rawIncidenceRotationRows code leftCount rightCount).rotation
  right := reversePerm (Fin code.edgeCount)

noncomputable def physicalIncidenceMap :=
  toMapCode code (canonicalRotation code leftCount rightCount)

theorem physicalIncidenceMap_wellFormed :
    (physicalIncidenceMap code leftCount rightCount).WellFormed :=
  toMapCode_wellFormed code (canonicalRotation code leftCount rightCount)

/-- Forgetting the public dart ranks preserves the map permutations
and their restrictions to connected components. -/
def rawIncidencePermutationSystemIsomorphism :
    PermutationSystem.Isomorphism
      (rawIncidencePermutationSystem code leftCount rightCount)
      ((physicalIncidenceMap code leftCount rightCount).componentPermutationSystem
        (physicalIncidenceMap_wellFormed code leftCount rightCount)) where
  pointEquiv := dartEquiv code
  left_commutes := by
    intro dart
    change dartEquiv code ((rawIncidenceRotationRows code leftCount rightCount).rotation dart) =
      (physicalIncidenceMap code leftCount rightCount).rotation (dartEquiv code dart)
    rw [rawIncidenceRotationRows_rotation]
    exact (toMapCode_rotation_dart code (canonicalRotation code leftCount rightCount) dart).symm
  right_commutes := by
    intro dart
    change dartEquiv code (flipDart dart) =
      (physicalIncidenceMap code leftCount rightCount).pairing (dartEquiv code dart)
    exact (toMapCode_pairing_dart code (canonicalRotation code leftCount rightCount) dart).symm

/-- An accepted native code supplies a zero component Euler defect on
the typed rotation with the same original incidence addresses. -/
theorem rawIncidencePermutationSystem_planarEulerMeasure_eq_zero
    (plane : code.IsPlane) :
    (rawIncidencePermutationSystem code leftCount rightCount).planarEulerMeasure = 0 := by
  let rawMap := physicalIncidenceMap code leftCount rightCount
  let well := physicalIncidenceMap_wellFormed code leftCount rightCount
  have embed : rawMap.IsPlanar :=
    (isPlane_iff_canonicalMapIsPlanar_of_incidence code leftCount rightCount).mp plane
  rw [(rawIncidencePermutationSystemIsomorphism code leftCount rightCount).planarEulerMeasure_eq]
  change (rawMap.componentPermutationSystem well).planarEulerMeasure = 0
  exact rawMap.componentPermutationSystem_planarEulerMeasure_zero well embed


end SymPlGH.Bridge
