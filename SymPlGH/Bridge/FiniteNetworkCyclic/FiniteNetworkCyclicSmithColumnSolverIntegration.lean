module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnForwardWordComparison
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedSmithContract

/-!
# One column step applied to a supplied cyclic Smith solver

The transformed system's solution word is a new-coordinate word.
A solver coset for that system is printed in the old coordinates by
the source-paid forward coset printer. This theorem records the exact
membership and solution equation at every canonical new word.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical

/-- The old-coordinate printed word equals the numeric solver's
change-of-variables word in the preceding theorem. -/
theorem cyclicColumnForwardFramedWordProgram_eq_numericEquiv
    (modulus count scalar : ℕ) (hpositive : 0 < modulus)
    (source target : Fin count) (hdistinct : source ≠ target)
    (word : CanonicalLabelWord modulus count) :
    (cyclicColumnForwardFramedWordProgram modulus).run
        (((scalar, source.val), target.val), word.val) =
      (columnForwardNumericWordEquiv modulus count hpositive
        source target (scalar : ZMod modulus) hdistinct word).val := by
  rw [cyclicColumnForwardFramedWordProgram_run_eq modulus count
    scalar hpositive source target hdistinct word.val
      word.property.1 word.property.2]
  exact columnForwardWord_eq_numericEquiv modulus count hpositive
    source target (scalar : ZMod modulus) hdistinct word

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
