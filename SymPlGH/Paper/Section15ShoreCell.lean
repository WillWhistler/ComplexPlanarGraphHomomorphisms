module

public import SymPlGH.Paper.Section15StepsAnchoredGradesFull
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell

/-!
# The cell at the printed self-passages

The cell `shoreCell X` keeps every input of the cell `X` (Lemma 15.17) and replaces its fine code datum by
`withShoreSelf X.M X.d`, whose fine family has the self-passages `R_L`, `R_R` of the shores (Lemma 15.16). Such a cell
exists at every support pair (`exists_shoreCell`), and Lemma 15.28 holds at it (`shoreCell_15_28`).
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- **The cell with the printed self-passages**: the inputs of `X`, both transfers and the outer opening included,
with the fine code datum whose self-passages are those of the shores. -/
def shoreCell (X : RNatCell S C finite) : RNatCell S C finite :=
  { X with d := withShoreSelf X.M X.d }

/-- The fine family of `shoreCell X` has the self-passages of the shores. -/
theorem shoreCell_passages (X : RNatCell S C finite) :
    ShoreSelfPassages (shoreCell X).M (shoreCell X).d :=
  withShoreSelf_shoreSelfPassages X.M X.d

/-- **A cell with the printed self-passages exists** at every support pair (Lemma 15.16, Lemma 15.17). -/
theorem exists_shoreCell (S : ChargedSupportInputs D period pair) (C : FramedCyclicPresentation D period)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots) :
    ∃ X : RNatCell S C finite, ShoreSelfPassages X.M X.d := by
  obtain ⟨X⟩ := exists_rnatCell S C finite roots
  exact ⟨shoreCell X, shoreCell_passages X⟩

/-- **Lemma 15.28 at the cell with the printed self-passages.** -/
theorem shoreCell_15_28 (X : RNatCell S C finite) :
    type_of% ((lemma_15_28_full X.M).2 (shoreCell X).d (shoreCell_passages X)) :=
  (lemma_15_28_full X.M).2 (shoreCell X).d (shoreCell_passages X)

end SymPlGH.Paper.Section15Steps

