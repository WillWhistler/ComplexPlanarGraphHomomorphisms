module

public import SymPlGH.Problem.Primary.PrimaryOpenLiteralRows

/-!
# The projected product at the original ordered ports

Splitting the private colours gives two anchored child values on
the same plane graph. Pins split into the same two coordinates.
The original degree-dependent phase stays outside the class sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH
open scoped Classical BigOperators

private theorem map_pinIndicator {K L X : Type*} [Field K] [Field L] [DecidableEq X]
    (φ : K →+* L) (s : Option X) (x : X) :
    φ (pinIndicator s x) = pinIndicator s x := by
  cases s with
  | none => exact map_one φ
  | some a => by_cases h : x = a <;> simp [pinIndicator,h]

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r q m p modulus odd even n : ℕ}
    (D : TwinPhaseCompletionData F l r q q) {word : Fin n → Bool}

variable {row column : Fin q ≃ Fin m × Fin p}
    (A : D.PrimaryFourierChild (row.trans (Equiv.prodComm _ _))
      (column.trans (Equiv.prodComm _ _)) modulus odd)
    (C : D.PrimaryFourierChild row column modulus even)

local notation "oddPin" => Sum.map (Prod.fst ∘ row) (Prod.fst ∘ column)
local notation "evenPin" => Sum.map (Prod.snd ∘ row) (Prod.snd ∘ column)

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
