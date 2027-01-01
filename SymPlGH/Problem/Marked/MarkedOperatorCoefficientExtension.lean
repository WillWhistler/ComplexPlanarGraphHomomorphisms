module

public import SymPlGH.Problem.TwoSorted.TwoSortedCoefficientBoundary
public import SymPlGH.Problem.Marked.MarkedRightCableTable

/-!
# Fixed coefficient extension of a marked cut

The graph, physical ports and signed currents are unchanged.
Only the exact coefficients of the original mark labels are
embedded, and the complete operator table is embedded entrywise.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)

variable {l r a b n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {F : ExactFieldPresentation} (embed : P.field.K →+* F.K)

namespace ResidueBoundaryGadget

/-- Enlarging the coefficient field preserves every exposed current. -/
theorem portCurrent_coefficientExtend {w : Fin n → Bool} (G : ResidueBoundaryGadget R w) (i : Fin n) :
    (G.coefficientExtend embed).portCurrent i = G.portCurrent i := by
  let input := G.input
  have current (v : ShoreVertices input.graph.val) :
      (R.coefficientExtend embed).vertexCurrent (FieldedInput.coefficientEquiv embed input) v =
        R.vertexCurrent input v := by
    cases v <;>
      simp [ResiduePalette.vertexCurrent,ResiduePalette.currentAt,FieldedInput.coefficientEquiv,
        List.map_map,Function.comp_def]
  exact current (G.ports i)

end ResidueBoundaryGadget

namespace MarkedRectangularOperator

variable {u : Fin a → Bool} {v : Fin b → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}

/-- Use the original marked placement over the larger exact field. -/
def coefficientExtend (G : MarkedRectangularOperator R u v p q) :
    MarkedRectangularOperator (R.coefficientExtend embed) u v p q where
  gadget := G.gadget.coefficientExtend embed
  entry i := by
    change R.CurrentNeutral (u i) ((G.gadget.coefficientExtend embed).portCurrent (Fin.castAdd b i.rev) + p i)
    rw [ResidueBoundaryGadget.portCurrent_coefficientExtend]
    exact G.entry i
  exit i := by
    change R.CurrentNeutral (v i) ((G.gadget.coefficientExtend embed).portCurrent (Fin.natAdd a i) - q i)
    rw [ResidueBoundaryGadget.portCurrent_coefficientExtend]
    exact G.exit i

/-- The table of the coefficient extension is the embedded table. -/
@[simp] theorem table_coefficientExtend (G : MarkedRectangularOperator R u v p q) :
    (G.coefficientExtend embed).table = G.table.map embed := by
  ext y x
  exact G.gadget.coefficientExtend_tensor embed (operatorContour x y)

end MarkedRectangularOperator

namespace UniformNeutralMarkedOperator

end UniformNeutralMarkedOperator

end SymPlGH.TwoSorted
