module

public import SymPlGH.Problem.White.WhiteBigonHostRecipe
public import SymPlGH.Problem.White.WhiteBigonParallelPaidValue

/-!
# Read the open value of the stored white-bigon host

The outer closure and the retained old inputs use the same order
as their physical adjacent host factors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted

variable {Slot Strip : Type} {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

local notation "M" => Matrix I I K

end SymPlGH.Record

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.Permutation CopyPartition SymPlGH.TwoSorted

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed}
  {Slot Strip : Type} {S : PermutationSystem (Fin n)}

local notation "M" => Matrix I I ℂ

end SymPlGH.Record
