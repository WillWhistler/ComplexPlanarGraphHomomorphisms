module

public import SymPlGH.Problem.Native.NativeQuotientClasses
public import SymPlGH.Problem.NeutralUnaryTorsionRatio
public import SymPlGH.Core.Finite.FiniteProductInverseCompatibility

/-!
# The normalized conjugate of a paid compensated mark

A positive physical phase power makes the mark class-constant.
Its torsion ratios descend to the original mark, so the inverse
of the normalized mark supplies its conjugate in the same field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.ProductCompatibility
open SymPlGH
open scoped Classical Matrix

variable {L K : Type} [Field K]

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r q b u : ℕ}
  (D : TwinPhaseCompletionData F l r q q) {tag : Fin 2}

local notation "Dom" => crossDomains l r
local notation "Colour" => Fin (l+r)

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
