module

public import SymPlGH.Problem.Native.NativePaidInteriorBlocks

/-!
# Recover the natural paid interior from its exact block squares

A genuine cap computes the two forward block equations on the old
input cut and the numbered loop. These equations certify the
categorical body of the very same paid rectangle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH.CopyPartition SymPlGH.PhysicalPassage SymPlGH.TwoSorted.NativeOccupiedCut
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}

local notation "Packet" => NativeSourceOneSegment sources one

end SymPlGH.TwoSorted.NativeSourceOneSegment
