module

public import SymPlGH.Paper.Section15StepsLiftsContractionColumnCut
public import SymPlGH.Paper.Section15StepsBothSidesColumnsContraction

/-!
# Section 15.11, Lemma 15.42 (8a) for the passages of the fine classes of columns at every place

The transfer wire at one number of rows has finite power rays, so (8a) holds for the passages through the mirror strings
at one number of rows carried by the edge; with the lists of any sort passed by `ρ'` and the cuts by the place
absorbing the blocks, this gives (8a) for the passages `c_R` of the fine classes of columns at every place.

* `colCut_capConcat_place`: (8a) for the carried passages at one number of rows;
* `colsPass_capConcat_place`: **(8a) for the passages of the fine classes of columns at every place**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section ColsPlace

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

include xfer roots conj keep positive in
/-- **(8a) for the passages of the fine classes of columns at one number of rows** (Lemma 15.42): the passages through
the mirror strings returning to the place, carried by the edge, pass the contraction. -/
theorem colCut_capConcat_place :
    CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M) :=
  colCut_capConcat M (transfer_finitePowerRaysC M xfer roots conj keep positive 0 0)

include xfer roots conj keep positive d in
/-- **(8a) for the passages of the fine classes of columns at every place** (Lemma 15.42 with Lemma 15.39). -/
theorem colsPass_capConcat_place {N : ℕ} (sort : Fin N → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    CapConcatPasses M (shoreKindCharts M) sort pc (colsPass M sort pc) :=
  colsPass_capConcat M xfer roots conj keep positive d (transfer_finitePowerRaysC M xfer roots conj keep positive 0 0)
    (colCut_capConcat_place M xfer roots conj keep positive) sort hpc

end Corner

end ColsPlace

end SymPlGH.Paper.Section15Steps
