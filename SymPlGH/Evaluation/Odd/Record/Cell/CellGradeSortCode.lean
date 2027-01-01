module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradePasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWordCodeFrobenius
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellLetterCodes
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLetterDataOf
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The grade code of the cell as a code given at its left letters (Section 15)

Lemma 15.17 (a code of the cell on a word, with the passages of the word through the
letters, is a new code given at its left letters), Lemma 15.17 (the grades `G = G_R × G_L`), Lemma 15.17 (the grade
code among the codes of the cell).

At the cell of a support pair (`RNatCell`):

* `gradeWordCode`: **the grade code as a code on the word of the squares of the two probes** (`CellWordCode`), from
  the range Frobenius algebra `gradeCode` with its unscaled product and unit (`CellWordCode.ofRangeFrobenius`);
* `gradeLetterPasses`: the passages of the word through `W` and `Wᵛ` (`LetterPasses`, from `gradeLetterPass`), with the
  projection of the code as the projection of the passages;
* `gradeLetterData`: the data of the grade code at its opened word (`CellLetterData`, `cellLetterDataOf`), from the old
  naturality of the readings of actual maps, of the product and of the unit, and the flips of the reference points;
* `gradeSortCode`, `gradeLeftCode`: the grade code as a code of the cell (`CellSortCode`) and as a new code given at
  its left letters, at a period above `2`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.AlphY Notation.LObjY Notation.EActY

/-- **The grade code as a code on the word of the squares of the two probes** (for Lemma 15.17): the
projection of the range Frobenius algebra with its product and unit before scaling. -/
def gradeWordCode : CellWordCode Y Y.gradeWord Y.gradeCode.e Y.gradeMul₀ Y.gradeUnit₀ :=
  CellWordCode.ofRangeFrobenius Y Y.gradeCode Y.gradeCode_mul Y.gradeCode_unit Y.gradeScale_mul_inv
    Y.gradeCode_e_actual Y.gradeMul₀_actual Y.gradeUnit₀_actual Y.gradeScale_field Y.gradeScale_inv_field

/-- **The passages of the word of the grade code through `W` and `Wᵛ`** (Lemma 15.17), with the projection of the code
as the projection of the passages. -/
def gradeLetterPasses :
    LetterPasses (AlphY) Y.gradeWord Y.gradeCode.e.hom Y.gradeCode.e.hom Y.gradeMul₀.hom Y.gradeUnit₀.hom where
  pass := Y.gradeLetterPass
  pass_actual := Y.gradeLetterPass_actual
  natE := Y.gradeLetterPass_natE
  natPi := Y.gradeLetterPass_natE
  natMul := Y.gradeLetterPass_natMul
  natUnit := Y.gradeLetterPass_natUnit
  mate := Y.gradeLetterPass_mate

/-- The projection of a code on its range reads, through the embedding of the range, as the projection of the word.
-/
theorem cellWordCode_projR_eq {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u) :
    K.embR * K.codeR.P * K.embRᴴ = rhat Y e := by
  have h1 : K.codeR.P = 1 := Codes.FrobCode.compress_P K.code K.rangeIso K.rangeIso_iso K.rangeIso_range
  rw [h1, Matrix.mul_one, K.embR_range]

open scoped Notation.KG_PG

/-- **The data of the grade code at its opened word** (Lemma 15.17): from the old naturality of the readings of
actual maps, of the product and of the unit of the grade code, and the flips of the reference points; the projection
of the code on its range reads as the projection of the word. -/
theorem gradeLetterData
    (oldMul : CodeFamily.Carrier.Hom ((oldCarrier S (keptWord Y Y.gradeWord)).tensor
      (oldCarrier S (keptWord Y Y.gradeWord))) (oldCarrier S (keptWord Y Y.gradeWord)) (KG).mulW)
    (oldUnit : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC S.outer) (oldCarrier S (keptWord Y Y.gradeWord))
      (KG).unitW)
    (flipL : oldMix S (KG).codeR (keptWord Y Y.gradeWord) (KG).embR false *
        (Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ) ⊗ₖ (KG).codeR.P) =
      ((KG).codeR.P ⊗ₖ Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ)).submatrix id
        (Equiv.prodComm _ _))
    (flipR : oldMix S (KG).codeR (keptWord Y Y.gradeWord) (KG).embR true *
        (Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ) ⊗ₖ (KG).codeR.P) =
      ((KG).codeR.P ⊗ₖ Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ)).submatrix id
        (Equiv.prodComm _ _)) :
    CellLetterData Y (KG) (PG) :=
  cellLetterDataOf Y (KG) (PG)
    (by rw [Y.cellWordCode_projR_eq (KG)]; exact rhat_oldNatural Y (KG).he) oldMul oldUnit flipL flipR

/-- **The grade code as a code of the cell** (Lemma 15.17), with the data of the code at its opened
word. -/
def gradeSortCode (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) : CellSortCode Y where
  U := Y.gradeWord
  e := Y.gradeCode.e
  mu := Y.gradeMul₀
  u := Y.gradeUnit₀
  K := Y.gradeWordCode
  Pi := Y.gradeCode.e.hom
  Pw := Y.gradeLetterPasses
  Hd := Hd

end RNatCell

end SymPlGH.Evaluation.Odd.Record
