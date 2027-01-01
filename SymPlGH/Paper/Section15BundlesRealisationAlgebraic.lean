module

public import SymPlGH.Paper.Section15BundlesNormalizedRealisation
public import SymPlGH.Paper.Section15BundlesObjectsOfProjections
public import SymPlGH.Paper.Section15StepsShoreChartsBridge
public import SymPlGH.Evaluation.Odd.Record.Member.MemberAssembly
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedOuter
public import SymPlGH.Even.Direct.Route.RouteNamesAlgebraic
public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsHolds
public import SymPlGH.Paper.Section15StepsLiftsRealisationsRealisableStrings
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.ComplexEmbeddingAlgebraic

/-!
# The realisations of the bundles have algebraic entries

The range projection `ν_X^{-1} ρ_X ρ_X^*` of the realisation of a bundle is realisable at the place readouts, on the
ambient chart of the bundle, whose entries are algebraic; the palette is over a number field, so the projection has
algebraic entries (`bundleRangeProj_algebraic`), and so has the scale `ν_X` (`placeScale_algebraic`). The bundle of an
object reads its labels on an orthonormal basis of the range of its realisation with algebraic entries
(`BundleData.ofObject`, `normIso`), so its realisation has algebraic entries (`ofObject_bundleReal_algebraic`;
Theorem 13.32(a)(iv), Lemma 15.57).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

include M in
/-- The scale `ν_W` of a string at the place is algebraic. -/
theorem placeScale_algebraic (L : List FineLetter) : IsAlgebraic ℚ (((placeScale pair L : ℝ) : ℂ)) := by
  obtain ⟨-, t, ht⟩ := placeScale_field M L
  rw [← ht]
  exact isAlgebraic_complexEmbedding_record _ t

/-- The chart of the list wire has algebraic entries. -/
theorem shoreListChart_algebraic {N : ℕ} (sort : Fin N → Bool) :
    ∀ z x, IsAlgebraic ℚ (((shoreKindCharts M).listChart sort).chart z x) := by
  intro z x
  show IsAlgebraic ℚ (∏ j, (shoreKindCharts M).kindChart (sort j) (fun _ => z j) (x j))
  refine mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).prod_mem fun j _ => mem_algebraicClosure_iff.mpr ?_)
  rw [← outerCodeChart_eq_kindChart (charts := S.charts) (sort j)]
  exact S.outerCodeChart_algebraic _ _ _

/-- The chart of a string of legs has algebraic entries. -/
theorem shoreLegString_algebraic :
    ∀ T : List Bool, ∀ z x, IsAlgebraic ℚ (((shoreKindCharts M).legString T).chart z x)
  | [] => fun _ _ => isAlgebraic_one
  | b :: T => fun z x => by
    show IsAlgebraic ℚ (((shoreKindCharts M).legWord b).chart _ x.1 * ((shoreKindCharts M).legString T).chart _ x.2)
    exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).mul_mem
      (mem_algebraicClosure_iff.mpr (SymPlGH.Record.Direct.physicalPinChart_algebraic _ _ _))
      (mem_algebraicClosure_iff.mpr (shoreLegString_algebraic T _ _)))

/-- The chart of the list wire beside a string of legs. -/
abbrev bundleWordChart (T : List Bool) :=
  ((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString T)

/-- The chart of the list wire beside a string of legs has algebraic entries. -/
theorem bundleWordChart_algebraic (T : List Bool) : ∀ z x, IsAlgebraic ℚ ((bundleWordChart M T).chart z x) :=
  fun z x => mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).mul_mem
    (mem_algebraicClosure_iff.mpr (shoreListChart_algebraic M bundleSort _ _))
    (mem_algebraicClosure_iff.mpr (shoreLegString_algebraic M _ _ _)))

/-- **The range projection of the realisation of a bundle has algebraic entries**: it is realisable on the ambient
chart of the bundle. -/
theorem bundleRangeProj_algebraic (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))) :
    ∀ a b, IsAlgebraic ℚ (bundleRangeProj M xfer roots conj keep positive d hpc X a b) :=
  bank_entries_algebraic _ (bundleWordChart M _).iso (bundleWordChart M _).iso (bundleWordChart_algebraic M _)
    (bundleWordChart_algebraic M _)
    (rangeProj_place_realisable M xfer roots conj keep d positive bundleSort hpc
      (FPc := Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) X
      (bundleLift M xfer roots conj keep positive d hpc X
        (SymPlGH.Decision.Spaces.Pair.isoMat (bundleProj M xfer roots conj keep positive d hpc X))
        (SymPlGH.Decision.Spaces.Pair.isoMat_spec (bundleProj_herm M xfer roots conj keep positive d hpc X)
          (bundleProj_idem M xfer roots conj keep positive d hpc X)).1
        (SymPlGH.Decision.Spaces.Pair.isoMat_spec (bundleProj_herm M xfer roots conj keep positive d hpc X)
          (bundleProj_idem M xfer roots conj keep positive d hpc X)).2))

/-- **The realisation of the bundle of an object has algebraic entries** (Lemma 15.57, Theorem 13.32(a)(iv)). -/
theorem ofObject_bundleReal_algebraic {hpc : IsPlace M bundleSort pc}
    (X : BundleObject xfer roots conj keep positive d hpc) :
    ∀ a b, IsAlgebraic ℚ (bundleReal M xfer roots conj keep positive d hpc (BundleData.ofObject X).X
      (BundleData.ofObject X).i (BundleData.ofObject X).hi (BundleData.ofObject X).hii a b) :=
  bundleReal_normIso_algebraic M xfer roots conj keep positive d hpc X
    (bundleRangeProj_algebraic M xfer roots conj keep positive d hpc X) (placeScale_algebraic M X.word)

end SymPlGH.Paper.Section15Steps
