module

public import SymPlGH.Problem.Projected.ProjectedHostInverseFace
public import SymPlGH.Problem.Numbered.NumberedWhiteBigonFaceOrbit
public import SymPlGH.Problem.White.WhiteBigonProjectedLiveRoster
public import SymPlGH.Source.Permutation.PermutationCheckerboardReductionMoves
/-!
# Maintain the inverse face roster across the white splice

The two selected faces become the last row at their joined
face. The other trees stay at the compressed indices of their
original based faces. Every black face has one row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted Equiv.Perm

/-- One based projected tree for each black face of the current map. -/
structure ProjectedLiveFaceRoster {source : MapCode} {well : source.WellFormed}
    {step : FieldedCheckerboardStep} (C : FieldedCheckerboardCutRead source well step)
    (count : ℕ) (trees : ℕ → ProjectedHostTree) (base : Fin count → Fin C.current.dartCount) : Prop where
  reads : ∀ i, ProjectedHostReadsInverseFace (C.current.facePermutation C.plane.1)
    (Fin.val ∘ C.origin) (base i) (trees i.val)
  black : ∀ i, C.colour.faceColour (base i) = true
  unique : ∀ i j, (C.current.facePermutation C.plane.1).SameCycle (base i) (base j) → i = j
  covers : ∀ d, C.colour.faceColour d = true →
    ∃ i, (C.current.facePermutation C.plane.1).SameCycle (base i) d

end SymPlGH.Record
