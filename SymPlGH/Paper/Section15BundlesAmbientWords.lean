module

public import SymPlGH.Paper.Section15WordChartPinWords
public import SymPlGH.Paper.Section15StepsShoreChartsBridge
public import SymPlGH.Paper.Section15StepsLiftsPassing
public import SymPlGH.Evaluation.Odd.Record.Member.MemberAssembly
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedOuter
public import SymPlGH.Core.AlgebraicMatrixEntries
public import SymPlGH.Paper.Section15StepsBundlesTheta
public import SymPlGH.Even.Direct.Route.RouteNamesAlgebraic

/-!
# Section 15.11, Lemma 15.67: the ambient words of the bundles on the local palette

A bundle is realised on the string `𝒪 ⊗ (Vᵛ V Vᵛ V)ⁿ` of the coarse label wires and the legs (`bundleChart`). Its
ambient word is the pin word of that string (`bundleAmb`), with the chart of the string on it (`bundleAmbChart`): an
isometry vanishing off the typed tuples, with algebraic entries, whose identity is a member.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  (M : pair.ShoreMatrices C finite S.charts)

/-- **The list wire is typed**: the class chart of each number vanishes off the pins of its side. -/
theorem kindList_typed {N : ℕ} (sort : Fin N → Bool) : ((shoreKindCharts M).listChart sort).Typed := by
  intro z hz w
  obtain ⟨i, hi⟩ := not_forall.mp hz
  show ∏ j, (shoreKindCharts M).kindChart (sort j) (fun _ => z j) (w j) = 0
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [← outerCodeChart_eq_kindChart (charts := S.charts) (sort i)]
  exact outerCodeChart_typed S.charts (sort i) _ (fun h => hi (h 0)) _

/-- **The list wire has algebraic entries.** -/
theorem kindList_algebraic {N : ℕ} (sort : Fin N → Bool) :
    ∀ z x, IsAlgebraic ℚ (((shoreKindCharts M).listChart sort).chart z x) := by
  intro z x
  show IsAlgebraic ℚ (∏ j, (shoreKindCharts M).kindChart (sort j) (fun _ => z j) (x j))
  refine mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).prod_mem fun j _ => mem_algebraicClosure_iff.mpr ?_)
  rw [← outerCodeChart_eq_kindChart (charts := S.charts) (sort j)]
  exact S.outerCodeChart_algebraic _ _ _

/-- **A leg is typed**: it is one left pin. -/
theorem legWord_typed (b : Bool) : ((shoreKindCharts M).legWord b).Typed :=
  fun z hz x => pinChart_untyped false z hz x

/-- **A string of legs is typed.** -/
theorem legString_typed : ∀ T : List Bool, ((shoreKindCharts M).legString T).Typed
  | [] => fun _ hz _ => absurd (fun j => j.elim0) hz
  | b :: T => (legWord_typed M b).tensor (legString_typed T)

/-- **A string of legs has algebraic entries.** -/
theorem legString_algebraic : ∀ T : List Bool, ∀ z x, IsAlgebraic ℚ (((shoreKindCharts M).legString T).chart z x)
  | [] => fun _ _ => isAlgebraic_one
  | b :: T => fun z x => by
    show IsAlgebraic ℚ (((shoreKindCharts M).legWord b).chart _ x.1 * ((shoreKindCharts M).legString T).chart _ x.2)
    exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).mul_mem
      (mem_algebraicClosure_iff.mpr (SymPlGH.Record.Direct.physicalPinChart_algebraic _ _ _))
      (mem_algebraicClosure_iff.mpr (legString_algebraic T _ _)))

/-- **The string of a bundle realised over `n` blocks**: `𝒪 ⊗ (Vᵛ V Vᵛ V)ⁿ`. -/
abbrev bundleChart (n : ℕ) :
    WordChart (FramedCyclicPresentation.localPalette D period)
      ((shoreFamily M).Tup bundleSort × strType q (realPow n)) :=
  ((shoreKindCharts M).listChart bundleSort).tensor ((shoreKindCharts M).legString (realPow n))

/-- **The ambient word of a bundle realised over `n` blocks**: the pin word of its string. -/
abbrev bundleAmb (n : ℕ) : Word (Letter (FramedCyclicPresentation.localPalette D period)) :=
  wordChartPinWord (bundleChart M n).k fun i => ((bundleChart M n).side i, (bundleChart M n).current i)

theorem bundleAmb_fits (n : ℕ) : (bundleChart M n).Fits (bundleAmb M n) :=
  WordChart.fits_wordChartPinWord _

/-- **The ambient chart of a bundle realised over `n` blocks.** -/
abbrev bundleAmbChart (n : ℕ) :
    Matrix (Fin (len (bundleAmb M n)) → Fin q ⊕ Fin q) ((shoreFamily M).Tup bundleSort × strType q (realPow n)) ℂ :=
  (bundleChart M n).chartOn (bundleAmb_fits M n)

theorem bundleAmbChart_iso (n : ℕ) : (bundleAmbChart M n)ᴴ * bundleAmbChart M n = 1 :=
  WordChart.chartOn_iso _ _

theorem bundleAmbChart_typed (n : ℕ) :
    ∀ z, ¬ (∀ j, shoreSide (z j) = shores (bundleAmb M n) j) → ∀ x, bundleAmbChart M n z x = 0 :=
  WordChart.chartOn_typed ((kindList_typed M bundleSort).tensor (legString_typed M _)) _

theorem bundleAmbChart_algebraic (n : ℕ) : ∀ z x, IsAlgebraic ℚ (bundleAmbChart M n z x) :=
  WordChart.chartOn_algebraic (fun z x => mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).mul_mem
    (mem_algebraicClosure_iff.mpr (kindList_algebraic M bundleSort _ _))
    (mem_algebraicClosure_iff.mpr (legString_algebraic M _ _ _)))) _

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

/-- **The identity of the ambient word of a bundle is a member.** -/
theorem bundleAmb_wire (xfer : FineToLocal D period M.X hl hr) (positive : 0 < q) (n : ℕ) :
    (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q (realPow n))
        ((shoreFamily M).Tup bundleSort × strType q (realPow n)) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (bundleAmb M n))
        (shores (bundleAmb M n)) (currents (bundleAmb M n)) (currents (bundleAmb M n)) (bundleAmbChart M n)
        (bundleAmbChart M n) := by
  have h := (listChart_wire (M := M) xfer positive bundleSort).tensor (legString_wire (M := M) C positive (realPow n))
  rw [Matrix.one_kronecker_one] at h
  exact h.bank _ _

end SymPlGH.Paper.Section15Steps
