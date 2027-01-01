module

public import SymPlGH.Paper.Section15CentreScaleAtFineCut

/-!
# The inverse of the scale of the product of the centre (Lemma 15.69)

The scale of the product of the centre is `(d_B k²)⁻¹` (Lemma 15.66), so its inverse is `k² d_B`, with `d_B` and `k`
the scales of the vacuum of any fine cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Selection SymPlGH.Paper.Section15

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

/-- **The inverse of the scale of the product of the centre is `k² d_B`** (Lemma 15.69): `d_B` and `k` the scales of
the vacuum of any fine cut. -/
theorem centreScale_inv_eq (hpc : IsPlace M bundleSort pc) (c : FineCut d) :
    (((centreScale M xfer roots conj keep positive d hpc : ℝ) : ℂ))⁻¹ =
      ((c.vacuum.k : ℂ)) ^ 2 * (c.vacuum.V.dB : ℂ) := by
  rw [centreScale_eq M xfer roots conj keep positive d hpc c, inv_inv, mul_comm]

end SymPlGH.Paper.Section15Steps
