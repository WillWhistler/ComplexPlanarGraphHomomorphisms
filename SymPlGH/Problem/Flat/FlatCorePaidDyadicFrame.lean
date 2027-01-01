module

public import SymPlGH.Problem.Flat.FlatCoreUnaryFraming
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryLiveOddLeaf
public import SymPlGH.Problem.TwoSorted.TwoSortedFramingExtension
public import SymPlGH.Problem.TwoSorted.TwoSortedDyadicShift
/-!
# The paid two-primary entrance

Public nonhardness pays the unary framing in both query directions.
The two-power quotient period preserves the live odd-leaf criterion
while all physical twin phases keep their original periods.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
  [Nonempty (crossDomains l r 0)] [Nonempty (crossDomains l r 1)]

local notation "PublicBits" => SymPlGH.GHStatement.publicInputBits.toFinEncoding
local notation "PublicValue" => value D.originalPresentation.symmetricBlockPresentation
private abbrev ValueBits (E : ExactFieldPresentation) := valueBitEncoding E.toValueCodecPresentation

end SymPlGH.TwoSorted.TwinPhaseCompletionData
