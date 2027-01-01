module

public import SymPlGH.Algorithm.Pfaffian.MatchingCycleKasteleynCriterion
public import SymPlGH.Algorithm.Pfaffian.MatchingSupportedOrientation

/-!
# Matching-sign constancy on contributing selections

Zero-weight perfect selections contribute nothing to the Pfaffian or
the matching partition. A cycle flip between two nonzero selections
uses only edges from those selections, so every intermediate matching
also has nonzero weight product. This permits a supported version of
the decreasing-symmetric-difference sign argument.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical symmDiff

noncomputable section

/-- Toggling a subset of the symmetric difference of two contributing
perfect matchings retains a nonzero edge-weight product. -/
theorem weightProduct_flip_subset_symmDiff_ne_zero
    {K : Type} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (first second flip : Finset (Fin e))
    (hflip : flip ⊆ first ∆ second)
    (hfirstWeight : (∏ row ∈ first, (edges row).weight) ≠ 0)
    (hsecondWeight : (∏ row ∈ second, (edges row).weight) ≠ 0) :
    (∏ row ∈ first ∆ flip, (edges row).weight) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro row hrow
  rcases Finset.mem_symmDiff.mp hrow with ⟨hinFirst, _⟩ |
      ⟨hinFlip, hnotFirst⟩
  · exact (Finset.prod_ne_zero_iff.mp hfirstWeight) row hinFirst
  · rcases Finset.mem_symmDiff.mp (hflip hinFlip) with
        ⟨hinFirst, _⟩ | ⟨hinSecond, _⟩
    · exact False.elim (hnotFirst hinFirst)
    · exact (Finset.prod_ne_zero_iff.mp hsecondWeight) row hinSecond

end
end SymPlGH.Algorithm.Pfaffian
