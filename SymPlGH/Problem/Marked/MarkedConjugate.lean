module

public import SymPlGH.Problem.Marked.MarkedMirrorValue
public import SymPlGH.Problem.Cyclic.CyclicFieldConditions

/-!
# Conjugate a placed record at its original cut

The complementary edge bundles and negative-grade marks implement
the conjugated entries. Keeping the original cut lets the sewing
itself provide the spatial reflection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped Classical

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace ResidueBoundaryGadget

variable {word : Fin n → Bool} (G : ResidueBoundaryGadget R word) (M : MarkedMirrorPlacement R)

/-- Conjugate the palette labels in the original boundary order. -/
def conjugateMarked : ResidueBoundaryGadget R word where
  input := M.input G.input
  ports := G.ports
  typed := G.typed
  ordered := G.ordered.replicateEdgeOccurrences G.input.graph (fun _ => M.period-1)
  legal := M.law_off_boundary G.input _ G.legal

/-- Conjugating a marked record negates its port currents. -/
theorem conjugateMarked_current (i : Fin n) :
    (G.conjugateMarked M).portCurrent i = -G.portCurrent i :=
  M.vertexCurrent G.input (G.ports i)

/-- The tensor of a conjugated marked record is the conjugate of the tensor. -/
theorem conjugateMarked_tensor {K : Type} [CommSemiring K] (read opposite : P.field.K →+* K)
    (edge : ∀ x y, read (P.block x y ^ (M.period-1)) = opposite (P.block x y))
    (left : ∀ m x, read (P.leftFields.get (M.leftLabel m) x) = opposite (P.leftFields.get m x))
    (right : ∀ m y, read (P.rightFields.get (M.rightLabel m) y) = opposite (P.rightFields.get m y))
    (pins : Fin n → Fin l ⊕ Fin r) :
    read ((G.conjugateMarked M).tensor pins) = opposite (G.tensor pins) := by
  by_cases typed : ∀ i, shoreSide (pins i) = word i
  · simp only [tensor,ite_eq_left typed,conjugateMarked]
    exact M.pinnedValue read opposite edge left right G.input _ _
  · simp only [tensor,ite_eq_right typed,map_zero]

end ResidueBoundaryGadget

namespace FramedProductData

open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)

variable (D : FramedProductData P R)

/-- A fixed framed palette with a finite edge period supplies
actual conjugate replacements for all its labels. -/
theorem exists_markedConjugatePlacement
    (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1) :
    ∃ M : MarkedMirrorPlacement D.residuePalette,
      (∀ x y, P.field.complexEmbedding (D.presentation.block x y ^ (M.period-1)) =
        star (P.field.complexEmbedding (D.presentation.block x y))) ∧
      (∀ m x, P.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel m) x) =
        star (P.field.complexEmbedding (D.presentation.leftFields.get m x))) ∧
      (∀ m y, P.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel m) y) =
        star (P.field.complexEmbedding (D.presentation.rightFields.get m y))) := by
  obtain ⟨period,wide,_,_,leftDivides,rightDivides,root,_,_⟩ :=
    D.exists_cyclicTagPeriod entryPeriod positive periodic
  choose leftLabel left_grade leftRead using D.exists_leftFramedConjugate
  choose rightLabel right_grade rightRead using D.exists_rightFramedConjugate
  let M : MarkedMirrorPlacement D.residuePalette :=
    ⟨period,by omega,leftDivides,rightDivides,leftLabel,rightLabel,left_grade,right_grade⟩
  refine ⟨M,?_,leftRead,rightRead⟩
  intro x y
  let z : P.field.K := D.presentation.block x y
  change P.field.complexEmbedding (z ^ (period-1)) = star (P.field.complexEmbedding z)
  rw [map_pow]
  symm
  apply finiteOrderPhase_conjugate_eq_power _ period M.positive
  rw [← map_pow]
  exact (congrArg P.field.complexEmbedding (root x y)).trans (map_one P.field.complexEmbedding)

end FramedProductData
end SymPlGH.TwoSorted
