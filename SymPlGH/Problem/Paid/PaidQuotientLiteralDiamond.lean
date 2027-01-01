module

public import SymPlGH.Problem.Native.NativeQuotientReturnCompletion

@[expose] public section

attribute [local simp] Function.swap

/-!
# The literal opposite diamond of a paid quotient return

The new graph uses the selected chord at one occurrence. The two
physical twin sums and the common arm degree give the exact field
normalization. All earlier typed labels remain in the same query.
-/

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TypedPendant
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

local notation "Dom" => crossDomains l r

end SymPlGH.TwoSorted.TwinPhaseCompletionData
