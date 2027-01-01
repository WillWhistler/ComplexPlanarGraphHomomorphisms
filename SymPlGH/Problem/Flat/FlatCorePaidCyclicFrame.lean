module

public import SymPlGH.Problem.Cyclic.CyclicFramedPresentation
public import SymPlGH.Problem.Flat.FlatCorePaidLocalFrame
public import SymPlGH.Reduction.StructuredFiniteQueryFP

/-!
# Public queries for the cyclic palette of a normalized flat core

Select the local frame first, then the tag period and the exact
square-root extension. All recoveries return the original coordinate
encoding. The marked cyclic boundary condition uses that same frame.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement
open SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical Matrix

private abbrev ValueBits (E : ExactFieldPresentation) := valueBitEncoding E.toValueCodecPresentation

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
  [Nonempty (crossDomains l r 0)] [Nonempty (crossDomains l r 1)]

local notation "PublicBits" => SymPlGH.GHStatement.publicInputBits.toFinEncoding
local notation "PublicValue" => value D.originalPresentation.symmetricBlockPresentation

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
