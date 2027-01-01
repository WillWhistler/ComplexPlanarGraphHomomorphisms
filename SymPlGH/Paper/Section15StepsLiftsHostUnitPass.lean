module

public import SymPlGH.Paper.Section15StepsLiftsHostSupplyGradeZero
public import SymPlGH.Paper.Section15StepsLiftsHostUnitLaws

/-!
# Section 15.11, Lemma 15.43(i): the unit of the host passes an object of grade zero

**(H3)** at an idempotent place, with the two unit laws of the host (`hostMul_unit_left`,
`hostMul_unit_right`) supplied: `GradeZeroRange.passHostUnit_of_idem`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

include xfer conj keep

/-- **(H3)** The unit of the host passes an object of grade zero unchanged, at an idempotent place. -/
theorem GradeZeroRange.passHostUnit_of_idem (FH : FineHost M d sort pc FP) (X : GradeZeroRange M d sort pc FP)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) :
    HostUnit M sort pc (X.pass []) :=
  GradeZeroRange.passHostUnit xfer conj keep FH X (hostMul_unit_left M sort pc hp) (hostMul_unit_right M sort pc hp)

end SymPlGH.Paper.Section15Steps
