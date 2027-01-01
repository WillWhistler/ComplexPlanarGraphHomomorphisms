module

public import SymPlGH.Problem.NativeSource.NativeSourceOneBankChart
public import SymPlGH.Problem.White.WhiteBigonClearedBankWords
public import SymPlGH.Problem.Body.BodyWordMateEvaluation
/-!
# Assemble the natural chart comparisons of the original bank words

Only the individual wire placements and the ending unit are
needed. The grouped native charts and their naturality come
from the actual addressed word construction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH SymPlGH.NativeOwner SymPlGH.PhysicalPassage CategoryTheory MonoidalCategory
open SymPlGH.TwoSorted.NativeOccupiedCut SymPlGH.Record PlanarHom.MultiGraph.BodyContour

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed)

local notation "C" => NativeOccupiedCut.Category R embed
local notation "Host" => checkerboardHosts L Q
local notation "S" => NativeSourceOneSegment sources one

attribute [local irreducible] NativeSourceOneSegment.tape

end SymPlGH.TwoSorted.NativeSourceOneSegment
