module

public import SymPlGH.Paper.Section15StepsBundlesBraidBlock
public import SymPlGH.Paper.Section15StepsShoreChartsKinds
public import SymPlGH.Paper.Section15StepsWordChartBank
public import SymPlGH.Even.Record.ActionReaderLine
public import SymPlGH.Paper.Section15StepsBundlesTheta

/-!
# Section 15.11, Lemmas 15.57 and 15.59: the block braid is realisable

At the matrices of the shores the passage `P_{s, 𝒪_t}` of the list wire `s` through the tuples on `t` is realisable,
and so is its inverse: a code passes the tuples by the inverse of the passage of the list wire through its line, which
is realisable because the crossings of the outer codes are, and the adjoints of realisable maps are realisable. Read
through the joins of tuples, the block braid of two bundles is realisable on the list wire of two numbers of each kind,
and so is its inverse.

* `outerLineWord`: the outer code of a kind as a wire on one pin;
* `tupCarrier_pass_realisable`: the passage of a code through the tuples;
* `listBlockPass_realisable`, `listBlockPass_adjoint_realisable`;
* `bundleListChart_eq`: the list wire of two bundles is that of one bundle beside another;
* `bundleBraid_realisable`, `bundleBraid_adjoint_realisable`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.Paper.Section15 (tupCarrier)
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

local notation "LP" => FramedCyclicPresentation.localPalette D period

/-- **The outer code of a kind as a wire** on its pin. -/
def outerLineWord (r : Bool) : WordChart LP ((shoreFamily M).X r) where
  k := 1
  side := shores (outerCodeWord D period r)
  current := currents (outerCodeWord D period r)
  chart := outerCodeChart S.charts r
  iso := outerCodeChart_iso S.charts r

include xfer conj keep in
/-- **The passage of a code through the tuples is realisable**: the inverse of the passage of the list wire through
the line of the code. -/
theorem tupCarrier_pass_realisable {N : ℕ} (t : Fin (N + 1) → Bool) (r : Bool) :
    (tupCarrier (shoreFamily M) t).pass r ∈ (LP).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period r)) ((shoreKindCharts M).listChart t).side)
      (Fin.append ((shoreKindCharts M).listChart t).side (shores (outerCodeWord D period r)))
      (Fin.append (currents (outerCodeWord D period r)) ((shoreKindCharts M).listChart t).current)
      (Fin.append ((shoreKindCharts M).listChart t).current (currents (outerCodeWord D period r)))
      (orderedProductChart (outerCodeChart S.charts r) ((shoreKindCharts M).listChart t).chart)
      (orderedProductChart ((shoreKindCharts M).listChart t).chart (outerCodeChart S.charts r)) := by
  have h1 := kindList_framePassage_realisable M xfer t ((shoreFamily M).lineCarrier r) (outerLineWord M r)
    (outerCode_wire xfer S.charts r) (fun u => outerCode_cross xfer S.charts M.hL M.hR u r)
  have h2 := h1.adjoint C conj keep
  exact h2

include xfer conj keep in
/-- **The passage of the list wire `s` through the tuples on `t` is realisable.** -/
theorem listBlockPass_realisable {N : ℕ} (s t : Fin (N + 1) → Bool) :
    (((shoreKindCharts M).listChart s).tensor ((shoreKindCharts M).listChart t)).Realisable
      (((shoreKindCharts M).listChart t).tensor ((shoreKindCharts M).listChart s)) (listBlockPass (shoreFamily M) s t) :=
  kindList_framePassage_realisable M xfer s (tupCarrier (shoreFamily M) t) ((shoreKindCharts M).listChart t)
    (kindList_one_realisable M xfer t) (fun r => tupCarrier_pass_realisable M xfer conj keep t r)

include xfer conj keep in
/-- **The inverse passage is realisable.** -/
theorem listBlockPass_adjoint_realisable {N : ℕ} (s t : Fin (N + 1) → Bool) :
    (((shoreKindCharts M).listChart t).tensor ((shoreKindCharts M).listChart s)).Realisable
      (((shoreKindCharts M).listChart s).tensor ((shoreKindCharts M).listChart t))
      (listBlockPass (shoreFamily M) s t)ᴴ :=
  (listBlockPass_realisable M xfer conj keep s t).adjoint C conj keep

/-- **The list wire of two bundles** is that of one bundle beside another, read through the joins of tuples. -/
theorem bundleListChart_eq :
    (((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).listChart bundleSort)).reindex
      ((shoreFamily M).tupJoinEquiv bundleSort bundleSort).symm =
    (shoreKindCharts M).listChart (CodeFamily.appendSort bundleSort bundleSort) := by
  apply WordChart.Recast.eq
  refine ⟨rfl, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl
  · ext w Z
    show (∏ x : Fin 2, (shoreKindCharts M).kindChart (bundleSort x) (fun _ => w (Fin.castAdd 2 x))
        (((shoreFamily M).tupSplit bundleSort bundleSort Z).1 x)) *
      (∏ x : Fin 2, (shoreKindCharts M).kindChart (bundleSort x) (fun _ => w (Fin.natAdd 2 x))
        (((shoreFamily M).tupSplit bundleSort bundleSort Z).2 x)) =
      ∏ i : Fin (2 + 2), (shoreKindCharts M).kindChart (CodeFamily.appendSort bundleSort bundleSort i)
        (fun _ => w i) (Z i)
    rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_four]
    simp only [mul_assoc]
    rfl

include xfer conj keep in
/-- **The block braid of two bundles is realisable** on the list wire of two numbers of each kind. -/
theorem bundleBraid_realisable :
    ((shoreKindCharts M).listChart (CodeFamily.appendSort bundleSort bundleSort)).Realisable
      ((shoreKindCharts M).listChart (CodeFamily.appendSort bundleSort bundleSort))
      (blockBraid (shoreFamily M) bundleSort bundleSort) := by
  have h := ((listBlockPass_realisable M xfer conj keep bundleSort bundleSort).reindex_in
    ((shoreFamily M).tupJoinEquiv bundleSort bundleSort).symm).reindex_out
    ((shoreFamily M).tupJoinEquiv bundleSort bundleSort).symm
  rw [bundleListChart_eq, submatrix_submatrix] at h
  exact h

include xfer conj keep in
/-- **The inverse of the block braid of two bundles is realisable.** -/
theorem bundleBraid_adjoint_realisable :
    ((shoreKindCharts M).listChart (CodeFamily.appendSort bundleSort bundleSort)).Realisable
      ((shoreKindCharts M).listChart (CodeFamily.appendSort bundleSort bundleSort))
      (blockBraid (shoreFamily M) bundleSort bundleSort)ᴴ :=
  (bundleBraid_realisable M xfer conj keep).adjoint C conj keep

end SymPlGH.Paper.Section15Steps
