module

public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoHostCharts
public import SymPlGH.Source.Map.MapOrbitPortList

public import SymPlGH.Source.Permutation.PermutationMarkedWordErasure
public import SymPlGH.Source.Permutation.PermutationNonloopEdgeSurvivorSuccessor
public import SymPlGH.Source.Numeric.NumericCheckerboardDegreeTwoCorrect

/-!
# Surviving host turns after a degree-two contraction

On the black host the two deleted flags occur consecutively. Its
surviving predecessor bypasses both, and every other turn is
unchanged in the old addresses.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem.DegreeTwoCut

open MapCode Equiv Equiv.Perm Permutation

variable {n : ℕ} {S : PermutationSystem (Fin n)} (cut : S.DegreeTwoCut)

private abbrev face := S.left * S.right

end SymPlGH.Source.PermutationSystem.DegreeTwoCut
