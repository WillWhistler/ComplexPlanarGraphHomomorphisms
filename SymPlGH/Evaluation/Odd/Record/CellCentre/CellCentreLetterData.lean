module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreFlips
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOldUnit
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreSelfPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeSortCode

/-!
# The data of the centre code of the cell at its opened word (Lemma 15.17)

Lemma 15.17 (the centre code on the host word),
Lemma 15.17 (the mixed point flip).

The centre code on the host word (`zWordCode`) has its data at its opened word (`centreLetterDataOld`): the readings of
actual maps are natural for the outer codes (`rhat_oldNatural`), so are its product and unit (`CellWordCode.oldMul`,
`CellWordCode.oldUnit`), and the copied points cross it literally (`CellWordCode.host_flipL`,
`CellWordCode.host_flipR`). Hence the centre code is a code of the cell (`centreSortCodeOld`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

/-- A map equal to a map of carriers is a map of carriers. -/
theorem hom_of_eq {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {P : F.Carrier X} {Q : F.Carrier Z} {M M' : Matrix Z X ℂ} (e : M = M')
    (h : CodeFamily.Carrier.Hom P Q M') : CodeFamily.Carrier.Hom P Q M :=
  e ▸ h

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The data of the centre code at its opened word** (Lemma 15.17). -/
theorem centreLetterDataOld : CellLetterData Y (zWordCode Y) (centreLetterPasses Y) :=
  cellLetterDataOf Y (zWordCode Y) (centreLetterPasses Y)
    (hom_of_eq (Y.cellWordCode_projR_eq (zWordCode Y)) (rhat_oldNatural Y (zWordCode Y).he))
    (CellWordCode.oldMul (zWordCode Y)) (CellWordCode.oldUnit (zWordCode Y))
    (CellWordCode.host_flipL (zWordCode Y)) (CellWordCode.host_flipR (zWordCode Y))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
