module

public import SymPlGH.Problem.Paid.PaidMarkedRowDiamond
public import SymPlGH.Problem.Paid.PaidQuotientPumpSelection

@[expose] public section

attribute [local simp] Function.swap

/-!
# Rank selection in a jointly paid marked bank

The literal opposite diamond extends the first return's whole
marked language. The second shore is maximized at the original
ratio among extensions retaining this language.
-/

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation
open Matrix SymPlGH.Core
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q b u : ℕ}
  {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

local notation "Dom" => crossDomains l r
local notation "Colour" => Fin (l+r)

namespace PaidQuotientPump

/-- The same numbered binary payment used with a prescribed finite
list of unary marks and their original shore policies. -/
abbrev MarkedAccess (X : D.PaidQuotientPump tag) (U : Fin u → Colour → F.K)
    (marks : Fin u → Fin 2 → Prop) :=
  DomainProductQuery F.planarHomBasis X.payment.tables U (fun _ => 1) Dom X.payment.policy marks
    SymPlGH.GHStatement.publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
    (value D.originalPresentation.symmetricBlockPresentation)

end PaidQuotientPump
end SymPlGH.TwoSorted.TwinPhaseCompletionData
