module

public import SymPlGH.Paper.Section15BundlesLabelsActUnit
public import SymPlGH.Paper.Section15BundlesLabelsActMul
public import SymPlGH.Paper.Section15BundlesLabelsActDagger

/-!
# Lemma 15.68: the bundles of `J` and `J′` act on the doubled wire by a dagger action

The action `υ_J` of the bundle of `J` (`b = true`) or `J′` (`b = false`) on the doubled wire is a dagger action of its
code (`bundlePairAct_placeAction`): multiplicative for the bundled product (`bundlePairAct_mul`), the unit acting as
the identity (`bundlePairAct_unit`), and the adjoint of a slice the action after the cup
(`bundlePairAct_dagger_of_mul`).

Paper: Lemma 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open scoped Matrix Kronecker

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
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **Lemma 15.68: the bundle of `J` or `J′` acts on the doubled wire by a dagger action of its code.** -/
theorem bundlePairAct_placeAction (lxfer : LocalToFine D period M.X hl hr) (hpc : IsPlace M bundleSort pc) (b : Bool) :
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc b).code.PlaceAction
      (bundlePairAct M xfer roots conj keep positive d hpc b) :=
  ⟨bundlePairAct_mul M xfer roots conj keep positive d lxfer hpc b, bundlePairAct_unit M xfer roots conj keep positive d hpc b,
    fun h => bundlePairAct_dagger_of_mul M xfer roots conj keep positive d hpc b
      (bundlePairAct_mul M xfer roots conj keep positive d lxfer hpc b) h⟩

end SymPlGH.Paper.Section15Steps
