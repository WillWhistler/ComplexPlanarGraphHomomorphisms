module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCupCore
public import SymPlGH.Evaluation.Odd.Structure.PassMirrorFlips
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The mirror of the passages of the blocks of the host, over the alphabet of the cell (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

The vacuum strand of each block of the host passes the cup of the wire literally (`RNatCell.blockPassCupNatural`, the
genuine mates), so it is natural for the cap `W Wᵛ → 𝟙` of the one-letter words (`RNatCell.cellLetterCap`); its
product passes as the cable of its two inputs and its unit passes literally (`LiftVacuum.flipMul`, `flipUnit`). Hence
the two bends of the passages of the block through `W` and `Wᵛ` through the cap of the letters and the Frobenius form
of the block agree (`RNatCell.cellPassMirror_words`), the input of the mirror of the passage at the record.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.VacY Notation.ExtY Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY Notation.AWY Notation.XB

/-- **The vacuum strands of the host pass the cup of the wire** (Lemma 15.16): every lift passes it literally. -/
theorem blockPassCupNatural (b : Bool) : (XB b).Natural (cellCupW Y) :=
  Detectors.Alpha.cupWW_natural (D := ExtY) (S := (ExtY).side) (side := id)
    (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
    (FixY) (HutY) Y.vacLaw b

/-- **The Frobenius form of the vacuum of a block passes the letter `Wᵛ` of the one-letter words**: the cable of the
passages of the vacuum strand followed by the form is the form beside the letter. -/
theorem cellBlockForm_flip (b : Bool) :
    (α_ (blockWord Y b) (blockWord Y b) (wireListWord Y [false])).hom ≫
        (blockWord Y b ◁ blockPassMap Y b false) ≫ (α_ (blockWord Y b) (wireListWord Y [false]) (blockWord Y b)).inv ≫
        (blockPassMap Y b false ▷ blockWord Y b) ≫ (α_ (wireListWord Y [false]) (blockWord Y b) (blockWord Y b)).hom ≫
        (wireListWord Y [false] ◁ (((VacY) b).alg.mul ≫ (AWY).adjoint ((VacY) b).alg.unit)) =
      (((𝟙 (blockWord Y b) ⊗ₘ 𝟙 (blockWord Y b)) ≫ (((VacY) b).alg.mul ≫ (AWY).adjoint ((VacY) b).alg.unit)) ▷
        wireListWord Y [false]) ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  have hm := DetectorPassage.MulFlip.tensor (X := XB b)
    (((VacY) b).flipMul (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract)
      (fun k => ((URealY) k).unit_retract) (FixY) (HutY) Y.vacLaw (.inl false))
    (DetectorPassage.mulFlip_unit (XB b) ((VacY) b).alg.mul)
  have hu := DetectorPassage.UnitFlip.tensor (X := XB b)
    (((VacY) b).flipUnit (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract)
      (fun k => ((URealY) k).unit_retract) (FixY) (HutY) Y.vacLaw (.inl false))
    (DetectorPassage.unitFlip_unit (XB b) ((VacY) b).alg.unit)
  exact DetectorPassage.passMirror_hflip (X := XB b) hm hu

end RNatCell

end SymPlGH.Evaluation.Odd.Record
