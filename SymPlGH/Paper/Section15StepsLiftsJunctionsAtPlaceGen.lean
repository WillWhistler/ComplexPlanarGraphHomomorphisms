module

public import SymPlGH.Paper.Section15StepsLiftsJunctionsAtPlace
public import SymPlGH.Paper.Section15StepsLiftsLawsGen

/-!
# Section 15.11, Lemma 15.38 (7g): a junction at the place, over a variable kind chart `K`

For strings `T`, `T'` returning to a place `p_c`, the part of `(T T')^c` cut by `p_c` at the junction is the image of
`T^c ⊗ T'^c` under the concatenation (`junctionCut`). The passages of the fine classes **pass the junctions at the place**
(`PassesJunctionsAtPlace`) when, on that part, the passage through `(T T')^c` is the passage through `T^c` followed by
that through `T'^c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts)
  (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {N : ℕ} (sort : Fin N → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

/-- **The concatenation cut by the place at the junction**: `ε_{T,T'} (T^c ⊗ T'^c)`, from `(𝒩 ⊗ T) ⊗ (𝒩 ⊗ T')` onto
`𝒩 ⊗ T T'`. -/
def junctionCutGen (T T' : List Bool) :
    Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (T ++ T'))
      ((CodeFamily.Tup (shoreFamily M) sort × strType q T) × (CodeFamily.Tup (shoreFamily M) sort × strType q T')) ℂ :=
  strConcat K sort T T' *
    (returning K sort pc T ⊗ₖ returning K sort pc T')

/-- **The passages pass the junctions at the place** (Lemma 15.38, 7g, a junction at the place): for all strings `T`,
`T'` and both sides, `c_{T T'} (1 ⊗ ε (T^c ⊗ T'^c)) = (ε (T^c ⊗ T'^c) ⊗ 1) (c_T then c_{T'})`. -/
def PassesJunctionsAtPlaceGen {d : FineCodeData M.X charts.right charts.left}
    (FPc : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc T) : Prop :=
  ∀ (b : Bool) (T T' : List Bool),
    finePassOfGen (FPc (T ++ T')) b * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ junctionCutGen M K sort pc T T') =
      (junctionCutGen M K sort pc T T' ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
        successiveCarrierPassage (finePassOfGen (FPc T) b) (finePassOfGen (FPc T') b)

end SymPlGH.Paper.Section15Steps
