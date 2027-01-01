module

public import SymPlGH.Paper.Section15PairsOfLoopsSelfPassage
public import SymPlGH.Paper.Section15BundlesCentrePairObjects

@[expose] public section

/-!
# Lemma 15.66 at the objects `J` and `J′` of grade zero

The structure `J` of piece labels (`b = true`) and its mirror `J′` (`b = false`) are objects of grade zero, the
ranges of the projections of the pairs of loops (Lemma 15.67). Their product `ι^* v (ι ⊗ ι)`, read through the
inclusion `ι` of the object, and every multiple of it, is unchanged when it is preceded by the passage of the object
through itself (Lemma 15.66).

* `lemma_15_66_pairLoops_cross`: **Lemma 15.66, the self-passage law of `J` and `J′`**, at the objects of grade zero;
* `pairLoopsBundle_cross`: the same at the bundles of `J` and `J′`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Objects

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

/-- **Lemma 15.66, the self-passage law of `J` (`b = true`) and of `J′` (`b = false`)**: at the object of grade
zero of the pairs of loops, with inclusion `ι`, every multiple `s • ι^* v (ι ⊗ ι)` of the product of pairs read on
the object is unchanged when it is preceded by the passage of the object through itself. -/
theorem lemma_15_66_pairLoops_cross (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (b : Bool) (s : ℂ) :
    (s • pairsMul₀ d b (pairLoopsRange M d sort pc FP xfer conj keep b).incl) *
        (pairLoopsRange M d sort pc FP xfer conj keep b).cross (pairLoopsRange M d sort pc FP xfer conj keep b) =
      s • pairsMul₀ d b (pairLoopsRange M d sort pc FP xfer conj keep b).incl :=
  pairsMul₀_cross_smul d b (pairLoopsRange M d sort pc FP xfer conj keep b).iso
    (pairLoopsRange_range xfer conj keep b) s

end Objects

section Bundles

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **Lemma 15.66 at the bundles of `J` and `J′`**: the product `ι^* v (ι ⊗ ι)` of the bundle is unchanged when it is
preceded by the passage of the object through itself. -/
theorem pairLoopsBundle_cross (hpc : IsPlace M bundleSort pc) (b : Bool) :
    pairsMul₀ d b (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl *
        (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.cross
          (pairLoopsBundle M xfer roots conj keep positive d hpc b).X =
      pairsMul₀ d b (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl :=
  pairsMul₀_cross d b (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.iso
    (pairLoopsRange_range xfer conj keep b)

end Bundles

end SymPlGH.Paper.Section15Steps
