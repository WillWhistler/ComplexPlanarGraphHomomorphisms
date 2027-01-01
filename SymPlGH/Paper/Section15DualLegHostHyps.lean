module

public import SymPlGH.Paper.Section15StepsLiftsMoritaAssemblyGen
public import SymPlGH.Paper.Section15DualLegPlaceLawsInstances

/-!
# Lemma 15.43(iv) for the dual leg: the hypotheses on the host and the lift at a place

At the charts `K′ = dualLegCharts M` (the leg `Vᵛ`, its dual `V`), the laws of the legs at a place of the distinguished
classes hold (`LegPlaceLaws.dualLeg`), so the hypotheses of Lemma 15.43(iv) on the place hold with the same constant
`c = |S| |T| / q` as at the shore, and an object whose passage through the host of `K′` is unitary on the host and
passes its product has a lift at `K′`.

* `hostHyps_of_isPlaceK'`: the hypotheses of Lemma 15.43(iv) at a place, at the charts `K′`;
* `liftAt_exists_shoreK'`: **the lift at a place** at the charts `K′`.

Paper: Lemma 15.43(iv); Lemma 15.17(a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {s : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded []))) ℂ}

include xfer roots conj keep positive in
/-- **The hypotheses of Lemma 15.43(iv) at a place, for the dual leg**: at the charts `K′` and a place of the
distinguished classes, an object whose passage through the host of `K′` is unitary on the host and passes its product
satisfies the hypotheses of Lemma 15.43(iv), with `c = |S| |T| / q`. -/
theorem hostHyps_of_isPlaceK' (hpc : IsPlace M sort pc) (hU : HostUnitaryGen M (dualLegCharts M) sort pc s)
    (hP : HostProductGen M (dualLegCharts M) sort pc s) :
    HostHypsGen (dualLegCharts M) pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) s :=
  hostHyps_of_isPlaceGen (L := LegPlaceLaws.dualLeg M xfer roots conj keep positive sort hpc) hpc hU hP

include xfer roots conj keep positive in
/-- **Lemma 15.43(iv), the lift at a place, for the dual leg**: at the charts `K′` and a place of the distinguished
classes, an object whose passage through the host of `K′` is unitary on the host and passes its product has a lift
`X^♮`. -/
theorem liftAt_exists_shoreK' (hpc : IsPlace M sort pc)
    (cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ)
    (hU : HostUnitaryGen M (dualLegCharts M) sort pc (cX [])) (hP : HostProductGen M (dualLegCharts M) sort pc (cX [])) :
    Nonempty (LiftAt (dualLegCharts M) sort pc Xo cX) :=
  liftAt_exists_shoreGen (L := LegPlaceLaws.dualLeg M xfer roots conj keep positive sort hpc) hpc cX hU hP

end SymPlGH.Paper.Section15Steps
