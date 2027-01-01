module

public import SymPlGH.Problem.Paid.PaidNumberedDiamondSamples
public import SymPlGH.Problem.Native.NativeSchurPayment
public import SymPlGH.Problem.Source.SourceDomainAliasBatch

/-!
# Pay the same numbered samples through the original chord roster

A two-label word uses the actual cross edge and the already paid
chord. The host also admits the sampled chord as a third label.
The compiler keeps the first two occurrences and replaces only
that third label, copying the entire numbered annular word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution PlanarHom.TypedGadgetAppend
open PlanarHom.PrescribedDomains PlanarHom.HomogeneousSourceOrientation PlanarHom.FiniteLanguageAliases
open SymPlGH.TypedPendant
open scoped Classical Matrix

private abbrev oldZero : Template := identityTemplate (0 : Fin 2)
private abbrev oldOne : Template := identityTemplate (1 : Fin 2)

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]

local notation "U" D => extendedUnaries (Fin.elim0 : Fin 0 → C → K) D

namespace TwinPhaseCompletionData.PaidNativeSchurBinary

variable {F : ExactFieldPresentation} {l r c d : ℕ} {D : TwinPhaseCompletionData F l r c d}
variable {tag : Fin 2} {A : Matrix (Fin (l+r)) (Fin (l+r)) F.K}

end TwinPhaseCompletionData.PaidNativeSchurBinary
end SymPlGH.TwoSorted
