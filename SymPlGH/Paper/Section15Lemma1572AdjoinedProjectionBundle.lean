module

public import SymPlGH.Paper.Section15Lemma1572AdjoinedProjectionActions
public import SymPlGH.Paper.Section15Lemma1572BundlePairCrossings

/-!
# Lemma 15.72(iii): the projection `E''` at the joint family of the bundles

For a central idempotent `z` of the algebra of numberings of the joint family of the bundles, the projection
`E'' = J L_z Jᴴ` of the adjoined frame beside the string of legs of the new points:

* `adjoinedProj_actsCommute_bundle`: commutes with the two actions of the list algebra of the adjoined frame, the
  pairs of the bundles being related by the units of the bundles;
* `adjoinedProjK_actsCommute`: the same at the sort in the form `k + 1 + 2`.

Paper: Lemma 15.72(iii) (realisable central projections lie in `𝒞`); Lemmas 15.17, 15.58.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Codes.FrameChain SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

variable {k : ℕ} {Cs : (jointFamily lxfer W).Coords} (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))

/-- **`E''` commutes with the two actions of the list algebra of the adjoined frame** (Lemma 15.72(iii), the realisable
central projections), for a central idempotent `z` of the algebra of numberings of the joint family of the bundles. -/
theorem adjoinedProj_actsCommute_bundle {z : Fin k → ℂ} (hz : RegAlgCentral (frobRegAlg R) z)
    (hzz : regAlgProd (frobRegAlg R) z z = z) :
    ActsCommute M (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O)
      (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)
      (adjoinedProj M xfer roots conj keep positive d lxfer W R O z) :=
  adjoinedProj_actsCommute M xfer roots conj keep positive d lxfer W R O hz hzz
    (bundleRel M xfer roots conj keep positive d lxfer W)
    (bundleRel_relLeftOn M xfer roots conj keep positive d lxfer W _)
    (bundleRel_relCross M xfer roots conj keep positive d lxfer W)
    (bundleRel_relMix M xfer roots conj keep positive d lxfer W)
    (bundleRel_relMixOpened M xfer roots conj keep positive d lxfer W)
    (bundleRel_pairRightCarriedOn M xfer roots conj keep positive d lxfer W Cs O _)

/-- **`E''` commutes with the two actions at the sort in the form `k + 1 + 2`.** -/
theorem adjoinedProjK_actsCommute {k' : ℕ} (h : O.n + 2 * Fintype.card (Σ t, Cs.X (Sum.inr t)) = k' + 1)
    {z : Fin k → ℂ} (hz : RegAlgCentral (frobRegAlg R) z) (hzz : regAlgProd (frobRegAlg R) z z = z) :
    ActsCommute M (adjoinedSortK M xfer roots conj keep positive d lxfer W O h)
      (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs) (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)
      (adjoinedProjK M xfer roots conj keep positive d lxfer W R O h z) :=
  actsCommute_matCast M _ _ _ (adjoinedProj_actsCommute_bundle M xfer roots conj keep positive d lxfer W R O hz hzz)

end SymPlGH.Paper.Section15Steps
