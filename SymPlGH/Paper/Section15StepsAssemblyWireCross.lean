module

public import SymPlGH.Paper.Section15StepsLiftsWireCrossMate
public import SymPlGH.Paper.Section15StepsSingleLiftsRangeRule
public import SymPlGH.Paper.Section15StepsLiftsVectorPasses

/-!
# Section 15.11, Lemma 15.54 ((10j)) at the passages of Lemma 15.39

At a place `p_c`, for the passages `bothSidesFP` of Lemma 15.39, the lift of a single wire satisfies (L1)
(Lemma 15.50), the range rule (Lemma 15.53), and its lifted unit passes every string (the vector `𝟙` passes every
padded string); with the caps of the leg uncut (Lemma 15.52) this gives Lemma 15.54.

* `bothSides_wireCross`: **Lemma 15.54** at the passages of Lemma 15.39.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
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
  (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (Corner.stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (Corner.p1C M) (Corner.colCut M))

include hR hC in
/-- **Lemma 15.54 ((10j) One single-wire lift passes another)**, at the passages of Lemma 15.39: for the lift `P` of a
single wire at the place `c`, with the caps of the leg uncut (Lemma 15.52), and the lift `Q` of a single wire at the
place `c'` with a realisation that carries its lifted unit to a positive multiple of `𝗎_{c'}`, the passage `c_{P,Q}`
has the laws of Lemma 15.54 and (PR1)–(PR4). -/
theorem bothSides_wireCross {N : ℕ} {sort : Fin (N + 1) → Bool} {pc pc' : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
    {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}
    (hcaps : capsUncut_statement (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))
      (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc))
    (b b' : Bool)
    (Pw : LiftedString (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))
      [(b, false)])
    (Qw : LiftedString (FP := FP') [(b', false)])
    (ρ : Matrix ((shoreFamily M).Tup sort × strType q (realPow 1)) Qw.Λ.L ℂ) (ν : ℝ) :
    wireCross_statement b b' Pw Qw ρ ν := by
  have h39 := Corner.finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc
  refine wireCross xfer conj keep hpc hpc' h39 (Corner.bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc)
    hcaps b b' Pw Qw ρ ν (rangeRule_bothSides xfer roots conj keep positive d hpc b Pw) (rule_L1_string hpc h39 Pw)
    (fun uP huP => liftedVectorPasses_of_transparent hpc Pw (realPow 1) _ uP huP fun s => ?_)
  have h := Corner.bothSides_cutStringThrough_ones M xfer roots conj keep positive d hR hC hpc [(b, false)]
    (realPow 1) s
  simp only [one_mul, mul_one]
  exact h

end SymPlGH.Paper.Section15Steps
