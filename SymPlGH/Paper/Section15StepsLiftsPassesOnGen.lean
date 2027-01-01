module

public import SymPlGH.Paper.Section15StepsLiftsPassesOn

/-!
# (7h): the passages of the fine classes through the range of a projection over a variable `K`

The declarations of `Section15StepsLiftsPassesOn` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)),
with the passages of the fine classes through the strings of `K`. Each name carries the suffix `Gen`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

/-- **The passages of the fine classes of the side `b`** through a wire that they pass, given as the range of a
projection. -/
def finePassOfOnGen {T : List Bool}
    {Q : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q T) (CodeFamily.Tup (shoreFamily M) sort × strType q T) ℂ}
    (W : FinePassesOn K sort (shoreFineWires M d) pc T Q) : (b : Bool) →
    Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q T) × fineWire d b)
      (fineWire d b × (CodeFamily.Tup (shoreFamily M) sort × strType q T)) ℂ
  | false => W.cL
  | true => W.cR

end Shores

end SymPlGH.Paper.Section15Steps
