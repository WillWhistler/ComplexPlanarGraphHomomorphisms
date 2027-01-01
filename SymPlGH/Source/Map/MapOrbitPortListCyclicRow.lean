module

public import SymPlGH.Source.Map.MapForwardOrbitTour
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic

/-!
# Uniqueness of a cyclic orbit row

A nonempty duplicate-free row that follows a permutation at every
cyclic successor is exactly the permutation's orbit list started at
the row's first entry. The statement includes singleton fixed-point
rows, as required by the finite-map vertex convention.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- A duplicate-free cyclic row is the exact forward orbit list of its
first entry when its displayed successor is the permutation action. -/
theorem orbitPortList_eq_of_cyclicRow
    {n : ℕ} (step : Equiv.Perm (Fin n))
    (row : List (Fin n))
    (hpositive : 0 < row.length)
    (hnodup : row.Nodup)
    (hnext : ∀ index : Fin row.length,
      step (row.get index) =
        row.get ((finRotate row.length) index)) :
    orbitPortList step (row.get ⟨0, hpositive⟩) = row := by
  let seed := row.get ⟨0, hpositive⟩
  have hiter (k : ℕ) :
      (step^[k]) seed =
        row.get ((finRotate row.length)^[k] ⟨0, hpositive⟩) := by
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ', Function.comp_apply, ih,
          hnext]
        simp only [Function.iterate_succ', Function.comp_apply]
  have hrowIter (index : Fin row.length) :
      (step^[index.val]) seed = row.get index := by
    have hcycle := congrArg
      (fun permutation : Fin row.length → Fin row.length =>
        permutation ⟨0, hpositive⟩)
      (finCycle_eq_finRotate_iterate (k := index))
    have hrotation :
        ((finRotate row.length)^[index.val])
          ⟨0, hpositive⟩ = index := by
      have hsum :
          (⟨0, hpositive⟩ : Fin row.length) + index = index := by
        ext
        simp [Fin.add_def, Nat.mod_eq_of_lt index.isLt]
      simpa only [finCycle_apply, hsum] using hcycle.symm
    simpa only [hrotation] using hiter index.val
  have hiterMem (k : ℕ) : (step^[k]) seed ∈ row := by
    rw [hiter]
    exact List.get_mem row _
  have hperm : List.Perm (orbitPortList step seed) row := by
    apply List.perm_of_nodup_nodup_toFinset_eq
      (orbitPortList_nodup step seed) hnodup
    ext dart
    simp only [List.mem_toFinset]
    constructor
    · intro hmem
      rw [orbitPortList_eq_range_iterate] at hmem
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hmem
      exact hiterMem k
    · intro hmem
      obtain ⟨index, hget⟩ := List.mem_iff_get.mp hmem
      apply (mem_orbitPortList_iff_sameCycle step seed dart).2
      refine ⟨index.val, ?_⟩
      simpa only [zpow_natCast, Equiv.Perm.iterate_eq_pow]
        using (hrowIter index).trans hget
  have hlength : (orbitPortList step seed).length = row.length :=
    hperm.length_eq
  apply List.ext_getElem hlength
  intro index horbit hrow
  have hfirst : (orbitPortList step seed)[index] =
      (step^[index]) seed := by
    have hopt : (orbitPortList step seed)[index]? =
        some ((step^[index]) seed) := by
      rw [orbitPortList_eq_range_iterate]
      simp [horbit]
    have hget : (orbitPortList step seed)[index]? =
        some ((orbitPortList step seed)[index]) := by
      simp [horbit]
    exact Option.some_inj.mp (hget.symm.trans hopt)
  have hsecond : (step^[index]) seed = row[index] := by
    exact hrowIter ⟨index, hrow⟩
  exact hfirst.trans hsecond

end SymPlGH.Source.MapCode
