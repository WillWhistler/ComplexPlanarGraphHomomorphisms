module

public import SymPlGH.Geometry.ContourWords
public import SymPlGH.Source.Numeric.NumericOrbitTourToList
public import SymPlGH.Source.Numeric.NumericPermutationOrbitCountProgram
public import SymPlGH.Problem.Binary.BinaryLowDegreePhysicalFixedOrbit

/-!
# The contour code of a spanning forest

Lemmas 17.22 and 15.7 and Section 13.

`contourCodeFrom flags table pairs` is the contour code written from the tree flags, the
numeric table of the contour step and the numeric pairing table: the roots are the least
darts of the cycles of the table (`numericVertexRepresentatives`), the walk of a root is its
numeric orbit tour, and the two cap lists are the stack scans (`capScanN`) of the off-tree and
the tree darts of the tour. For the tree flags of a spanning forest of a well-formed planar map
this code is correct (`contourCorrect_of_forest`).
-/

@[expose] public section

namespace SymPlGH.Geometry

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation Equiv
open SymPlGH.Algorithm.Pfaffian

/-- The stack scan on numbers, with the mate of `x` read from a table (`x` itself outside). -/
def capScanN (pairs : List ℕ) : List ℕ → List ℕ → List ℕ × List ℕ
  | st, [] => (st, [])
  | [], x :: w => capScanN pairs [x] w
  | t :: st, x :: w =>
      if x = pairs.getD t t then ((capScanN pairs st w).1, t :: (capScanN pairs st w).2)
      else capScanN pairs (x :: t :: st) w

/-- The successor table reads the step. -/
theorem getD_numericSuccessorTable {n : ℕ} (step : Fin n → Fin n) (x : Fin n) :
    (numericSuccessorTable step).getD x.val x.val = (step x).val := by
  simp [numericSuccessorTable, List.getD_eq_getElem?_getD]

/-- The numeric scan reads the scan of darts. -/
theorem capScanN_map (M : MapCode) : ∀ (st w : List (Fin M.dartCount)),
    capScanN (numericSuccessorTable M.pairing) (st.map Fin.val) (w.map Fin.val) =
      ((capScan M st w).1.map Fin.val, (capScan M st w).2.map Fin.val)
  | st, [] => by simp [capScanN, capScan]
  | [], x :: w => by
    simp only [List.map_nil, List.map_cons, capScanN, capScan]
    exact capScanN_map M [x] w
  | t :: st, x :: w => by
    simp only [List.map_cons, capScanN, capScan, getD_numericSuccessorTable]
    by_cases hx : x = M.pairing t
    · simp only [↓reduceIte, hx]
      have := capScanN_map M st w
      simp only [this, List.map_cons]
    · have hv : x.val ≠ (M.pairing t).val := fun e => hx (Fin.ext e)
      simp only [hv, ↓reduceIte, hx]
      have := capScanN_map M (x :: t :: st) w
      simpa using this

/-- The contour code written from the flags, the contour table and the pairing table. -/
noncomputable def contourCodeFrom (flags : List Bool) (table pairs : List ℕ) : ContourCode :=
  (flags, (numericVertexRepresentatives.run table).map fun r =>
    (r, (numericOrbitTour table r).length,
      (capScanN pairs [] ((numericOrbitTour table r).filter fun x => !flags.getD x false)).2,
      (capScanN pairs [] ((numericOrbitTour table r).filter fun x => flags.getD x false)).2))

/-! ### Walks of a permutation table -/

section Walk

variable {n : ℕ} (c : Perm (Fin n))

/-- The numeric tour of a permutation table is the walk of the permutation of the same
length. -/
theorem tour_eq_walk (r : Fin n) :
    numericOrbitTour (numericSuccessorTable c) r.val =
      ((List.range (numericOrbitTour (numericSuccessorTable c) r.val).length).map
        fun t => (c ^ t) r).map Fin.val := by
  by_cases hfix : c r = r
  · have h := numericOrbitTourProgram_fixedPoint c r hfix
    rw [numericOrbitTourProgram_run] at h
    rw [h]; simp
  · have hmoved : r ∈ c.supportFinset := Perm.mem_supportFinset_iff.2 hfix
    have h := numericOrbitTourProgram_permutation_toList c r hmoved
    rw [numericOrbitTourProgram_run] at h
    rw [h, List.length_map]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [Perm.getElem_toList]

/-- Facts about the walk of a root. -/
theorem tour_facts (r : Fin n) :
    0 < (numericOrbitTour (numericSuccessorTable c) r.val).length ∧
      (c ^ (numericOrbitTour (numericSuccessorTable c) r.val).length) r = r ∧
      ((List.range (numericOrbitTour (numericSuccessorTable c) r.val).length).map
        fun t => (c ^ t) r).Nodup ∧
      ∀ y, y ∈ (List.range (numericOrbitTour (numericSuccessorTable c) r.val).length).map
        (fun t => (c ^ t) r) ↔ c.SameCycle r y := by
  by_cases hfix : c r = r
  · have h := numericOrbitTourProgram_fixedPoint c r hfix
    rw [numericOrbitTourProgram_run] at h
    rw [h]
    refine ⟨by simp, by simpa using hfix, by simp, fun y => ?_⟩
    simp only [List.length_singleton, List.range_one, List.map_cons, pow_zero, Perm.one_apply,
      List.map_nil, List.mem_singleton]
    constructor
    · rintro rfl; exact Perm.SameCycle.refl _ _
    · intro hs
      obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
      rw [← hk, Perm.pow_apply_eq_self_of_apply_eq_self hfix]
  · have hmoved : r ∈ c.supportFinset := Perm.mem_supportFinset_iff.2 hfix
    have h := numericOrbitTourProgram_permutation_toList c r hmoved
    rw [numericOrbitTourProgram_run] at h
    have hlist : (List.range (c.toList r).length).map (fun t => (c ^ t) r) = c.toList r := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp [Perm.getElem_toList]
    rw [h, List.length_map, hlist]
    refine ⟨Perm.length_toList_pos_of_mem_supportFinset _ _ hmoved, ?_, Perm.nodup_toList c r,
      fun y => ?_⟩
    · rw [Perm.length_toList, ← Perm.pow_mod_card_supportFinset_cycleOf_self_apply, Nat.mod_self,
        pow_zero, Perm.one_apply]
    · rw [Perm.mem_toList_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, hmoved⟩⟩

end Walk

end SymPlGH.Geometry
