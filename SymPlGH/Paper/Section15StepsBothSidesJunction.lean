module

public import SymPlGH.Paper.Section15StepsBothSidesJunctionColumns
public import SymPlGH.Paper.Section15StepsLiftsJunctionsAtPlace
public import SymPlGH.Paper.Section15StepsAssemblyConcrete

/-!
# Section 15.11, Lemma 15.38 (7g): the passages of Lemma 15.39 pass the junctions at the place

At every place `p_c` of a list of any sort, the passages `c_L`, `c_R` of the fine classes of rows and of columns
through the strings returning to the place (Lemma 15.39) pass the junctions at the place: for both sides and all strings
`T`, `T'`, on the part of `(T T')^c` cut by the place at the junction, the passage through `(T T')^c` is the passage
through `T^c` followed by that through `T'^c`.

* `bothSides_passesJunctionsAtPlace`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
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
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

/-- **The passages of Lemma 15.39 pass the junctions at the place** (Lemma 15.38, 7g, a junction at the place): at
every place `p_c`, for both sides `b` and all strings `T`, `T'`,
`c_{T T'} (1 ⊗ ε (T^c ⊗ T'^c)) = (ε (T^c ⊗ T'^c) ⊗ 1) (c_T then c_{T'})`. -/
theorem bothSides_passesJunctionsAtPlace {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    PassesJunctionsAtPlace M sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc) := by
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive 0 0
  have hfinC := transfer_finitePowerRaysC M xfer roots conj keep positive 0 0
  intro b T T'
  cases b
  · exact rowsPass_junction M xfer roots conj keep positive d hfin sort hpc T T'
  · exact colsPass_junction M xfer roots conj keep positive d hfinC sort hpc T T'

end Corner

end SymPlGH.Paper.Section15Steps
