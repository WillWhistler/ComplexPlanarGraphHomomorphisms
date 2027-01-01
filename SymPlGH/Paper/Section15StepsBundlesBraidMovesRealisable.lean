module

public import SymPlGH.Paper.Section15StepsBundlesBraidCharts
public import SymPlGH.Paper.Section15StepsBundlesBraidBlockRealisable

/-!
# Section 15.11, Lemma 15.59: the extended renumberings are realisable

At the matrices of the shores, a realisable renumbering of the lists stays realisable when it is extended by further
lists on either side (`sufExt_realisable`, `preExt_realisable`), and the block braid of any two blocks of lists is
realisable (`blockBraid_realisable`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
open WordChart
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

include xfer positive in
/-- **A realisable renumbering beside further lists is realisable.** -/
theorem sufExt_realisable {n m : ℕ} {sA sB : Fin n → Bool}
    {β : Matrix ((shoreFamily M).Tup sB) ((shoreFamily M).Tup sA) ℂ} (w : Fin m → Bool)
    (hβ : ((shoreKindCharts M).listChart sA).Realisable ((shoreKindCharts M).listChart sB) β) :
    ((shoreKindCharts M).listChart (CodeFamily.appendSort w sA)).Realisable
      ((shoreKindCharts M).listChart (CodeFamily.appendSort w sB)) (sufExt (shoreFamily M) β w) := by
  have h := ((hβ.tensor (listChart_wire (M := M) xfer positive w)).reindex_in
    ((shoreFamily M).tupJoinEquiv w sA).symm).reindex_out ((shoreFamily M).tupJoinEquiv w sB).symm
  rw [listChart_appendSort, listChart_appendSort, submatrix_submatrix] at h
  exact h

include xfer positive in
/-- **A realisable renumbering after further lists is realisable.** -/
theorem preExt_realisable {n m : ℕ} {sA sB : Fin n → Bool}
    {β : Matrix ((shoreFamily M).Tup sB) ((shoreFamily M).Tup sA) ℂ} (z : Fin m → Bool)
    (hβ : ((shoreKindCharts M).listChart sA).Realisable ((shoreKindCharts M).listChart sB) β) :
    ((shoreKindCharts M).listChart (CodeFamily.appendSort sA z)).Realisable
      ((shoreKindCharts M).listChart (CodeFamily.appendSort sB z)) (preExt (shoreFamily M) z β) := by
  have h := (((listChart_wire (M := M) xfer positive z).tensor hβ).reindex_in
    ((shoreFamily M).tupJoinEquiv sA z).symm).reindex_out ((shoreFamily M).tupJoinEquiv sB z).symm
  rw [listChart_appendSort, listChart_appendSort, submatrix_submatrix] at h
  exact h

include xfer conj keep in
/-- **The block braid of two blocks of lists is realisable.** -/
theorem blockBraid_realisable {N : ℕ} (s t : Fin (N + 1) → Bool) :
    ((shoreKindCharts M).listChart (CodeFamily.appendSort t s)).Realisable
      ((shoreKindCharts M).listChart (CodeFamily.appendSort s t)) (blockBraid (shoreFamily M) s t) := by
  have h := ((listBlockPass_realisable M xfer conj keep s t).reindex_in
    ((shoreFamily M).tupJoinEquiv t s).symm).reindex_out ((shoreFamily M).tupJoinEquiv s t).symm
  rw [listChart_appendSort, listChart_appendSort, submatrix_submatrix] at h
  exact h

end SymPlGH.Paper.Section15Steps
