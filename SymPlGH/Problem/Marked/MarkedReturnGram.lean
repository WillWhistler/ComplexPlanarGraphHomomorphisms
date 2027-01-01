module

public import SymPlGH.Problem.Marked.MarkedTwoSidedReturn
public import SymPlGH.Problem.Marked.MarkedConjugate
public import SymPlGH.Problem.Marked.MarkedMirrorRecord
public import SymPlGH.Problem.Marked.MarkedRecordSewing
/-!
# Sew the adjoint across a two-sided marked return

The record and its conjugate share the same ordered cut. The
physical sewing reflects the second copy into the opposite
exterior order. The exact read is the adjoint-return product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped Classical BigOperators

variable {a b l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The negative of a neutral current is neutral. -/
theorem ResiduePalette.currentNeutral_neg (R : ResiduePalette P) (side : Bool)
    {x : R.PortCurrent} (zero : R.CurrentNeutral side x) : R.CurrentNeutral side (-x) := by
  cases side <;> simp_all [CurrentNeutral]

namespace MarkedTwoSidedReturn

variable {outside : Fin a → Bool} {wire : Fin b → Bool} {current : Fin b → R.PortCurrent}
  (T : MarkedTwoSidedReturn R wire current)
  (G : ResidueBoundaryGadget R (Fin.append outside wire))
  (record : ∀ j : Fin b, R.CurrentNeutral (wire j) (G.portCurrent (Fin.natAdd a j) + current j))
  (M : MarkedMirrorPlacement R)

variable {K : Type} [CommSemiring K] (read opposite : P.field.K →+* K)
  (edge : ∀ x y, read (P.block x y ^ (M.period-1)) = opposite (P.block x y))
  (left : ∀ m x, read (P.leftFields.get (M.leftLabel m) x) = opposite (P.leftFields.get m x))
  (right : ∀ m y, read (P.rightFields.get (M.rightLabel m) y) = opposite (P.rightFields.get m y))

end MarkedTwoSidedReturn

namespace FramedProductData

variable (D : FramedProductData P R)
  {outside : Fin a → Bool} {wire : Fin b → Bool} {current : Fin b → D.residuePalette.PortCurrent}

end FramedProductData
end SymPlGH.TwoSorted
