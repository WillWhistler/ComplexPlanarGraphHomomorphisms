module

public import SymPlGH.Paper.Section15StepsLiftsRuleL3Concrete
public import SymPlGH.Paper.Section15StepsLiftsRealUnitPassedRules
public import SymPlGH.Paper.Section15StepsLiftsRulesConcrete

/-!
# Section 15.11, Lemma 15.46, last sentence: the lift of every object of grade zero passes the realised units

At a place `c` and every place `c'`, for the passages `bothSidesFP` of Lemma 15.39 at `c'`, the lift at `c'` of every
object of grade zero passes the realised unit `𝗎_c` and its products unchanged: the lift satisfies (L3) and (L5)
(`bothSides_rule_L3`, `bothSides_rule_L5`), and `realUnit_passed_of_rules` applies.

* `realUnit_passed_statement`, `realUnit_passed_holds` (Lemma 15.46, last sentence).
* `realUnitPow_passed_holds`: the same for the products of the realised units.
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
  (lxfer : LocalToFine D period M.X hl hr)

variable (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (Corner.stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (Corner.p1C M) (Corner.colCut M))

/-- **Lemma 15.46, last sentence**: at a place `c`, the lift of every object of grade zero at every place `c'`, for the
passages of Lemma 15.39 at `c'`, passes the realised unit `𝗎_c` unchanged. -/
def realUnit_passed_statement {N : ℕ} (sort : Fin (N + 1) → Bool) (pc : (shoreFamily M).Tup sort → ℂ) : Prop :=
  IsPlace M sort pc → ∀ (pc' : (shoreFamily M).Tup sort → ℂ) (hpc' : IsPlace M sort pc')
    (X' : GradeZeroRange M d sort pc' (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)))
    (Y' : Lifted X'), LiftPassesUnchanged Y' realString (realUnit (shoreKindCharts M) sort pc)

include hR hC lxfer in
/-- **Lemma 15.46, last sentence** (`realUnit_passed_statement`). -/
theorem realUnit_passed_holds {N : ℕ} (sort : Fin (N + 1) → Bool) (pc : (shoreFamily M).Tup sort → ℂ) :
    realUnit_passed_statement M xfer roots conj keep positive d sort pc := by
  intro hpc pc' hpc' X' Y'
  exact realUnit_passed_of_rules lxfer xfer roots conj keep hpc hpc'
    (Corner.finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc')
    (Corner.bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc') Y'
    (Corner.bothSides_rule_L3 M lxfer xfer roots conj keep positive d hpc' Y')
    (Corner.bothSides_rule_L5 M lxfer xfer roots conj keep positive d hpc' Y')

include hR hC lxfer in
/-- **Lemma 15.46, last sentence, for the products of the realised units**: the lift at `c'` passes every product
`𝗎_c ⊗_𝒩 ⋯ ⊗_𝒩 𝗎_c` unchanged. -/
theorem realUnitPow_passed_holds {N : ℕ} {sort : Fin (N + 1) → Bool} {pc pc' : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
    {X' : GradeZeroRange M d sort pc' (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y' : Lifted X') (k : ℕ) : LiftPassesUnchanged Y' (realPow k) (realUnitPow M sort pc k) :=
  realUnitPow_passed_of_rules lxfer xfer roots conj keep hpc hpc'
    (Corner.finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc')
    (Corner.bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc') Y'
    (Corner.bothSides_rule_L3 M lxfer xfer roots conj keep positive d hpc' Y')
    (Corner.bothSides_rule_L5 M lxfer xfer roots conj keep positive d hpc' Y') k

end SymPlGH.Paper.Section15Steps
