module

public import SymPlGH.Bridge.Challenge.ChallengeVertexIncidencePlane
public import SymPlGH.Source.Permutation.PermutationContourRowsRotation
public import SymPlGH.Source.Permutation.PermutationContourRowsEquiv

/-!
# The canonical raw-code rotation as disjoint contour rows

Every complete edge incidence supplies one dart on each shore. The
ordered physical row words form a disjoint cover of the dart carrier.
The contour-row rotation is the canonical raw rotation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation

/-- Every physical left and right vertex contributes its ordered
dart word to the canonical contour presentation. -/
def rawContourRows (code : RawCode) : List (List (Dart code)) :=
  code.left.map (fun row => row.ports.map (fun edge => (edge, false))) ++
    code.right.map (fun row => row.ports.map (fun edge => (edge, true)))

/-- The contour rows concatenate to the left darts followed by the right darts. -/
theorem rawContourRows_flatten (code : RawCode) :
    (rawContourRows code).flatten =
      (sidePorts code.left).map (fun edge => (edge, false)) ++
        (sidePorts code.right).map (fun edge => (edge, true)) := by
  have hmap (rows : List (Row code.edgeCount)) (side : Bool) :
      (rows.map (fun row => row.ports.map
        (fun edge => (edge, side)))).flatten =
      (sidePorts rows).map (fun edge => (edge, side)) := by
    induction rows with
    | nil => rfl
    | cons row tail ih =>
        simp only [List.map_cons, List.flatten_cons,
          sidePorts, List.flatMap_cons, List.map_append]
        rw [ih]
        rfl
  simp only [rawContourRows, List.flatten_append]
  rw [hmap code.left false, hmap code.right true]

/-- The raw contour rows have no repeated darts. -/
theorem rawContourRows_nodup (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    (rawContourRows code).flatten.Nodup := by
  have hl : (sidePorts code.left).Nodup :=
    List.nodup_iff_count_eq_one.mpr (fun edge _ => hleft edge)
  have hr : (sidePorts code.right).Nodup :=
    List.nodup_iff_count_eq_one.mpr (fun edge _ => hright edge)
  rw [rawContourRows_flatten]
  apply List.nodup_append'.mpr
  refine ⟨hl.map (fun x y h => congrArg Prod.fst h),
    hr.map (fun x y h => congrArg Prod.fst h), ?_⟩
  apply List.disjoint_iff_ne.mpr
  intro left hdleft right hdright heq
  obtain ⟨edge, _, rfl⟩ := List.mem_map.mp hdleft
  obtain ⟨edge', _, rfl⟩ := List.mem_map.mp hdright
  cases heq

/-- The raw contour rows contain every dart. -/
theorem rawContourRows_full (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (dart : Dart code) : dart ∈ (rawContourRows code).flatten := by
  rcases dart with ⟨edge, side⟩
  rw [rawContourRows_flatten]
  cases side with
  | false =>
      apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨edge, List.count_pos_iff.mp (by rw [hleft edge]; decide), rfl⟩
  | true =>
      apply List.mem_append_right
      apply List.mem_map.mpr
      exact ⟨edge, List.count_pos_iff.mp (by rw [hright edge]; decide), rfl⟩

private theorem rawContourWord_formPerm_next {edgeCount : ℕ}
    (row : Row edgeCount) (side : Bool)
    (hnd : (row.ports.map (fun edge => (edge, side))).Nodup)
    (port : Fin row.ports.length) :
    (row.ports.map (fun edge => (edge, side))).formPerm
        (row.ports.get port, side) = (row.nextPort port, side) := by
  have h := List.formPerm_apply_getElem
    (row.ports.map (fun edge => (edge, side))) hnd
    port.val (by simp)
  simpa [Row.nextPort] using h

/-- Exact identification of the canonical raw-code rotation with
the contour rotation of its physical left and right row words. -/
theorem canonicalRotation_eq_rawContourRows
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    canonicalRotation code hleft hright =
      contourRowsRotation (rawContourRows code) := by
  classical
  have hnd := rawContourRows_nodup code hleft hright
  apply eq_contourRowsRotation_of_apply_eq
    (canonicalRotation code hleft hright) hnd
    (rawContourRows_full code hleft hright)
  intro word hword dart hdart
  have hwordnd := (List.nodup_flatten.mp hnd).1 word hword
  rcases List.mem_append.mp hword with hleftRow | hrightRow
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hleftRow
    obtain ⟨edge, hedge, rfl⟩ := List.mem_map.mp hdart
    obtain ⟨port, rfl⟩ := List.mem_iff_get.mp hedge
    exact ((canonicalRotation_matches code hleft hright).1 row hrow port).trans
      (rawContourWord_formPerm_next row false hwordnd port).symm
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hrightRow
    obtain ⟨edge, hedge, rfl⟩ := List.mem_map.mp hdart
    obtain ⟨port, rfl⟩ := List.mem_iff_get.mp hedge
    exact ((canonicalRotation_matches code hleft hright).2 row hrow port).trans
      (rawContourWord_formPerm_next row true hwordnd port).symm

/-- The same ordered physical rows in the integrated `MapCode` dart
numbering. -/
def mapContourRows (code : RawCode) :
    List (List (Fin (code.edgeCount * 2))) :=
  (rawContourRows code).map (List.map (dartEquiv code))

/-- The map contour rows are the raw contour rows under the dart equivalence. -/
theorem mapContourRows_flatten (code : RawCode) :
    (mapContourRows code).flatten =
      (rawContourRows code).flatten.map (dartEquiv code) := by
  unfold mapContourRows
  induction rawContourRows code with
  | nil => rfl
  | cons row tail ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append]
      rw [ih]

/-- The map contour rows have no repeated darts. -/
theorem mapContourRows_nodup (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    (mapContourRows code).flatten.Nodup := by
  rw [mapContourRows_flatten]
  exact (rawContourRows_nodup code hleft hright).map
    (dartEquiv code).injective

/-- The map contour rows contain every dart. -/
theorem mapContourRows_full (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (dart : Fin (code.edgeCount * 2)) :
    dart ∈ (mapContourRows code).flatten := by
  obtain ⟨old, rfl⟩ := (dartEquiv code).surjective dart
  rw [mapContourRows_flatten]
  exact List.mem_map.mpr
    ⟨old, rawContourRows_full code hleft hright old, rfl⟩

/-- Canonical `MapCode` vertex rotation is precisely the contour-row
rotation, not merely an orbit-equivalent permutation. -/
theorem toMapCode_canonicalRotation_eq_mapContourRows
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    (toMapCode code (canonicalRotation code hleft hright)).rotationPermutation
      (toMapCode_wellFormed code (canonicalRotation code hleft hright)) =
        contourRowsRotation (mapContourRows code) := by
  have hmap : transportPerm (dartEquiv code)
      (canonicalRotation code hleft hright) =
        contourRowsRotation (mapContourRows code) := by
    rw [canonicalRotation_eq_rawContourRows]
    exact contourRowsRotation_map_equiv_of_full
      (dartEquiv code) (rawContourRows code)
      (rawContourRows_nodup code hleft hright)
      (rawContourRows_full code hleft hright)
  apply Equiv.Perm.ext
  intro dart
  simp only [MapCode.rotationPermutation_apply]
  change (transportPerm (dartEquiv code)
    (canonicalRotation code hleft hright)) dart = _
  exact congrArg (fun perm : Equiv.Perm (Fin (code.edgeCount * 2)) =>
    perm dart) hmap

end SymPlGH.Bridge
