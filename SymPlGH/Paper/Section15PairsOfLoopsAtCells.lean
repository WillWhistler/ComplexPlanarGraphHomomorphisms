module

public import SymPlGH.Paper.Section15GradesStabAt
public import SymPlGH.Evaluation.Odd.Record.CellsJCutLawInputsOf

/-!
# Lemma 15.66 ((5b)) at the cells: the comparison code on the cut range

At every cell, the object `J` of the pairs of loops on the cut range of the end cut of the cell, with its product and
unit, is the comparison code of the cell (`RNatCell.jCutLawInputsOf`):

* `lemma_15_66_atCell`: **Lemma 15.66 at the cell**: the laws of an equality structure (a special dagger Frobenius
  code of the scale `n`, on an actual range fixing the vacuum), its product unchanged when it is preceded by the
  passage of `J` through itself (commutative), and the number `n` of its labels over each pair of summands is the
  order `|Γ₀|` of the group of the grades with a loop at a summand, which is the group of the grades fixing that
  summand and the same for every summand.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Paper.Section15
open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric

attribute [local instance] StrandComponent.positionGroup

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.66** ((5b) the pairs of loops are an even equality structure), at the cell: with
`I = Yc.jCutLawInputsOf`,
(1) the comparison code `J` on the cut range of the end cut of the cell has the laws of an equality structure with
`n = I.n` labels per pair of summands (`JCutCodeLaws`: `0 < n`, the special Frobenius laws of the scale `n`, the
range actual, the end cut fixing the vacuum);
(2) its product is unchanged when it is preceded by the passage of `J` through itself;
(3) at every summand `a`, `n` is the number of the grades with a nonzero loop at `a`, these grades are one group
`Γ₀` for all summands, and `Γ₀` is the group of the grades fixing `a`. -/
theorem lemma_15_66_atCell :
    Yc.JCutCodeLaws Yc.jCutLawInputsOf.Dm Yc.jCutLawInputsOf.n ∧
    Yc.JCutLiftComm Yc.jCutLawInputsOf.Dm Yc.jCutLawInputsOf.n Yc.jCutLawInputsOf.laws Yc.jCutLawInputsOf.scale
      Yc.jCutLawInputsOf.facts.hE ∧
    type_of% (SymPlGH.Paper.Section15.RNatCell.centreCut_gradesWithLoop_group Yc) :=
  ⟨Yc.jCutLawInputsOf.laws, Yc.jCutLawInputsOf.comm, SymPlGH.Paper.Section15.RNatCell.centreCut_gradesWithLoop_group Yc⟩

end SymPlGH.Paper.Section15Steps
