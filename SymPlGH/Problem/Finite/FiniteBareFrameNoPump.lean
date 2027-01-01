module

public import SymPlGH.Problem.Actual.ActualBinaryBareBoundary
public import SymPlGH.Problem.Native.NativeSchurActualClosure
public import SymPlGH.Core.RelativeClosedFinitePartition
public import SymPlGH.Core.PolynomialFeatureClosureSpan
public import SymPlGH.Core.AffinePolynomialClosure
public import SymPlGH.Core.ProjectiveFrame
public import SymPlGH.Core.OnePortGramProjection
public import SymPlGH.Core.OrdinaryReducedGramCoefficientRead
public import SymPlGH.Core.ProjectiveCoefficientExtension

/-!
# The bare parent frame excludes strict native series growth

Ordered cofacial binaries give exact bare tensors. A finite frame of
their rays persists under conic polynomial closure. Positive series
powers of any native return in that closure therefore have finitely
many rays in its own physical numbering.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.TypedPendant SymPlGH SymPlGH.Bridge
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

end SymPlGH.TwoSorted.TwinPhaseCompletionData
