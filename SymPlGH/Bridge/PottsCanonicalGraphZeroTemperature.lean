module

public import SymPlGH.Bridge.PottsCanonicalGraphCodeValue

/-!
# Zero-temperature graph colouring on the costed orbit graph

At edge weight `-1`, the fixed Potts matrix is zero on the diagonal
and one off it. The source-paid graph writer therefore presents the
ordinary proper-colouring count, for every finite colour domain and
every commutative coefficient ring.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem

/-- The Potts matrix at `-1` is zero on the diagonal and one off the diagonal. -/
theorem pottsPointMatrix_neg_one
    (K : Type*) [CommRing K] (q : ℕ) :
    pottsPointMatrix (q := q) (-1 : K) =
      (fun first second : Fin q =>
        if first = second then (0 : K) else 1) := by
  funext first second
  by_cases h : first = second <;>
    simp [pottsPointMatrix, h]

/-- The printed public graph's proper-colouring matrix value is the
map's exact `q`-colouring count. -/
theorem planarQColouringCount_eq_printedGraphMatrix
    (K : Type*) [CommRing K]
    (q : ℕ) (input : PlanarPottsInput) :
    (planarQColouringCount q input : K) =
      GraphMatrix.value
        (fun first second : Fin q =>
          if first = second then (0 : K) else 1)
        (pottsCanonicalGraphCheckedCodeProgram.run input) := by
  rw [← pottsPointMatrix_neg_one K q]
  exact (planarPottsQPointValue_neg_one K q input).symm.trans
    (planarPottsQPointValue_eq_printedGraphMatrix
      K q (-1) input)

/-- The proved three-colouring hardness anchor has the same exact
value as the zero-diagonal three-state graph matrix on the costed
orbit graph. -/
theorem planarThreeColouringCount_eq_printedGraphMatrix
    (K : Type*) [CommRing K]
    (input : PlanarPottsInput) :
    (planarThreeColouringCount input : K) =
      GraphMatrix.value
        (fun first second : Fin 3 =>
          if first = second then (0 : K) else 1)
        (pottsCanonicalGraphCheckedCodeProgram.run input) := by
  simpa only [planarQColouringCount_three] using
    planarQColouringCount_eq_printedGraphMatrix K 3 input

end SymPlGH.Bridge
