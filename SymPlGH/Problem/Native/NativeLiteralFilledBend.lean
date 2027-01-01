module

public import SymPlGH.Problem.Native.NativeOwnerPaidTraceCup
public import SymPlGH.Problem.Native.NativeFilledBend

/-!
# The literal filled state of the second completion
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.TwoSorted.MarkedOwnerCut CategoryTheory MonoidalCategory ExactPairing
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "E" => MarkedOwnerCut.Category R embed
local notation "U" => (Chart.unit (R := R) (embed := embed))
local notation "zeroCut" => (MeasuredCut.empty (R := R) (embed := embed))

set_option backward.isDefEq.respectTransparency.types false in
/-- The occupied identity is the original single marked chart projector. -/
def literalLabelIdentity (x : D.Label) :
    LiteralPayment (D.labelCut x) (D.labelCut x) (𝟙 (D.labelChart x).1) :=
  ⟨x.selected.projector,x.selected.projectorScale,(D.paidLabelIdentity x).read⟩

end SymPlGH.TwoSorted.NativeBankShoreData
