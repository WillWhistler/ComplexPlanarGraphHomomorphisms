module

public import SymPlGH.Source.Permutation.PermutationContourRowsRotation
public import SymPlGH.Source.Permutation.PermutationFormPermMappedWord

/-!
# Contour-row rotation under a dart renumbering

A disjoint complete row roster gives the same rotation after any
bijective renumbering of its darts. This connects challenge raw dart
names to the integrated `MapCode` finite dart names.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
private theorem map_flatten_rows (e : A → B) (rows : List (List A)) :
    (rows.map (List.map e)).flatten = rows.flatten.map e := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append]
      rw [ih]

/-- Complete disjoint contour rows commute with bijective dart
renumbering, including empty and singleton rows. -/
theorem contourRowsRotation_map_equiv_of_full
    (e : A ≃ B) (rows : List (List A))
    (hnodup : rows.flatten.Nodup)
    (hfull : ∀ a : A, a ∈ rows.flatten) :
    (e.symm.trans (contourRowsRotation rows)).trans e =
      contourRowsRotation (rows.map (List.map e)) := by
  classical
  have hflat : (rows.map (List.map e)).flatten = rows.flatten.map e :=
    map_flatten_rows e rows
  have hnd : (rows.map (List.map e)).flatten.Nodup := by
    rw [hflat]
    exact hnodup.map e.injective
  have hcover : ∀ b : B, b ∈ (rows.map (List.map e)).flatten := by
    intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [hflat]
    exact List.mem_map.mpr ⟨a, hfull a, rfl⟩
  apply eq_contourRowsRotation_of_apply_eq
    ((e.symm.trans (contourRowsRotation rows)).trans e) hnd hcover
  intro word hword b hb
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hword
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  have hmapped := (List.nodup_flatten.mp hnd).1 (row.map e)
    (List.mem_map.mpr ⟨row, hrow, rfl⟩)
  change e (contourRowsRotation rows (e.symm (e a))) =
    (row.map e).formPerm (e a)
  rw [e.symm_apply_apply,
    contourRowsRotation_apply_of_mem_row hnodup hrow ha]
  exact (formPerm_map_apply_of_mem row e hmapped a ha).symm

end SymPlGH.Source.Permutation
