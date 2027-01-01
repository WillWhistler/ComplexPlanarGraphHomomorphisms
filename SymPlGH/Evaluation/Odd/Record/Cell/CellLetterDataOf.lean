module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterReader
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterOld
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMerge
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairPassOld
public import SymPlGH.Evaluation.Odd.Record.Cell.CellKeptOld
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The data of a code of the cell at its opened word from old naturality (Lemma 15.17)

See Lemmas 15.17 and 13.19.

The data `CellLetterData` of a code of the cell with passages of its word through `W` and `Wᵛ` (`cellLetterDataOf`),
from the naturality of the readings of actual maps at the opened words for the outer codes (`rhat_oldNatural`), the
old naturality of the projection, the product and the unit of the code, and the flips of the reference points: the
passage of the pins past the base word (`cellPairPass_old`), the merge of two opened words (`mergeOpened_mem`), the
members of the half-passages (`letterPassA_left_mem`), their old naturality (`letterPassA_left_old`), the range of
the code (from `rhat_oldNatural` at the projection) and the readers (`cellReaderNew`, `cellReaderNewR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.TwoSorted.MarkedRectangularOperator

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.Lp Notation.LObjY Notation.AlphY Notation.EActY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} (Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)



/-- **The data of a code of the cell at its opened word** (Lemma 15.17), from the old naturality of the
projection, the product and the unit, and the flips of the reference points; the readings of actual maps at the opened
words are natural for the outer codes (`rhat_oldNatural`). -/
theorem cellLetterDataOf
    (oldP : CodeFamily.Carrier.Hom (oldCarrier S (keptWord Y U)) (oldCarrier S (keptWord Y U))
      (K.embR * K.codeR.P * K.embRᴴ))
    (oldMul : CodeFamily.Carrier.Hom ((oldCarrier S (keptWord Y U)).tensor (oldCarrier S (keptWord Y U)))
      (oldCarrier S (keptWord Y U)) K.mulW)
    (oldUnit : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC S.outer) (oldCarrier S (keptWord Y U)) K.unitW)
    (flipL : oldMix S K.codeR (keptWord Y U) K.embR false *
      (Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ) ⊗ₖ K.codeR.P) =
      (K.codeR.P ⊗ₖ Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ)).submatrix id
        (Equiv.prodComm _ _))
    (flipR : oldMix S K.codeR (keptWord Y U) K.embR true *
      (Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ) ⊗ₖ K.codeR.P) =
      (K.codeR.P ⊗ₖ Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ)).submatrix id
        (Equiv.prodComm _ _)) :
    CellLetterData Y K Pw :=
  have oldE : CodeFamily.Carrier.Hom (oldCarrier S (keptWord Y U)) (oldCarrier S (keptWord Y U))
      (K.embR * K.embRᴴ) := by
    rw [K.embR_range]
    exact rhat_oldNatural Y K.he
  { hpass := cellPairPass_old Y U
    hmerge := mergeOpened_mem Y.xfer S C Y.positive Y.conj Y.keep Y.roots _ _
    passMem := fun a ha h => letterPassA_left_mem Y Pw a ha h
    readerNew := cellReaderNew Y K Pw oldE (fun a ha h => letterPassA_left_old Y (rhat_oldNatural Y) Pw a ha h) flipL
    readerNewR := cellReaderNewR Y K Pw oldE (fun a ha h => letterPassA_left_old Y (rhat_oldNatural Y) Pw a ha h) flipR
    oldE := oldE
    oldP := oldP
    oldMul := oldMul
    oldUnit := oldUnit
    oldPass := fun a ha h => letterPassA_left_old Y (rhat_oldNatural Y) Pw a ha h
    flipL := flipL
    flipR := flipR }

end RNatCell

end SymPlGH.Evaluation.Odd.Record
