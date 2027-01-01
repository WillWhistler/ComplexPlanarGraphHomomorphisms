module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinAct
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegs
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPointActionOne
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersOfAction
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedActs
public import SymPlGH.Evaluation.Odd.Chains.MidActRightComm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellConjTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action of the comparison codes of a cell by the legs of a chart (Lemma 15.17)

See Section 15.

The comparison codes of the two fused letters act by the action with the pin moved of the legs of a chart
`χ : H → W Wᵛ` (`RNatCell.cellLegsAct`): on the first fused letter directly, on the second read along the source.
An action of the comparison codes is by legs (`RNatCell.ActsByLegs`) when it is the action of the points by the legs
of an actual chart, scaled by the value of a nonzero element of the field (the special-product scale of Lemma 15.17
kept in the action), whose right leg, moved to the letter `d` of the host (`RNatCell.cellLegRW`), crosses the right
actions of the two blocks through the passages of their vacuum strands (`RNatCell.LegsCrossBlocks`), the strands being
natural for that leg (`RNatCell.LegsNatural`), the chart fixed by the position at its output
(`RNatCell.LegsFixed`) and `H` a word in the wire.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY

/-- **The action of the comparison codes by the legs of a chart** `χ : H → W Wᵛ` (Lemma 15.17): on opened words
equal to that of `H H`, the action with the pin moved of the legs of `χ` on the first fused letter, and the same action
read along the source on the second. -/
def cellLegsAct (Dt : RNatSort → OpenedCode S) {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y (H ⊗ H)) :
    ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ :=
  fun j x => if j = 0 then cellPinAct Y (cellLegR Y χ) (cellLegL Y χ) (cast (congrArg (openedIdx S) (hw j)) x)
    else openedActOne D (fun x => cellPinAct Y (cellLegR Y χ) (cellLegL Y χ) (cast (congrArg (openedIdx S) (hw j)) x))
      x

open scoped Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2
  Notation.PassY

/-- **The right leg of a chart moved to the letter `d` of the host**, `d = Wᵛ ⊗ 𝟙`, by the right unitor. -/
def cellLegRW {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) :
    wireListWord Y [true] ⊗ H ⟶ wireListWord Y [true] :=
  ((ρ_ (cellWv Y)).hom ▷ H) ≫ cellLegR Y χ ≫ (ρ_ (cellWv Y)).inv

/-- **The right leg of a chart crosses the right actions of the two blocks** (Lemma 15.17): through the
passage of the vacuum strand of the block over `H`, the right action of the block and then the leg equal the leg and
then the right action of the block on `d`. -/
def LegsCrossBlocks {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) : Prop :=
  ∀ b : Bool, (α_ (wireListWord Y [true]) (blockWord Y b) H).hom ≫ (wireListWord Y [true] ◁ (PassY).pass b H) ≫
      (α_ (wireListWord Y [true]) H (blockWord Y b)).inv ≫ (Y.cellLegRW χ ▷ blockWord Y b) ≫ cellActD Y b =
    (cellActD Y b ▷ H) ≫ Y.cellLegRW χ

/-- **The left leg of a chart moved to the letter `dᵛ` of the host**, `dᵛ = W ⊗ 𝟙`, by the right unitor. -/
def cellLegLW {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) :
    H ⊗ wireListWord Y [false] ⟶ wireListWord Y [false] :=
  (H ◁ (ρ_ (cellW Y)).hom) ≫ cellLegL Y χ ≫ (ρ_ (cellW Y)).inv

/-- **The left leg of a chart crosses the turned right actions of the two blocks on `dᵛ`**
(Lemma 15.17): the left leg moved to `dᵛ` commutes with the turned right action of each block. -/
def LegsCrossBlocksL {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) : Prop :=
  ∀ b : Bool, Chains.RightLeftComm (cellTurnDv Y b) (Y.cellLegLW χ)

/-- **The strands of the vacuum lifts are natural for the right leg of a chart** (Lemma 15.17): the
passage of the strand of every block is natural for the right leg of the chart moved to `d`. -/
def LegsNatural {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) : Prop :=
  ∀ b : Bool, (Chains.StrandPassages.X (PassY) b).Natural (Y.cellLegRW χ)

open scoped Notation.AlphY Notation.PosEY

/-- **A chart fixed by the position of the cell at its output**: its realization followed by the left action of the
position is its realization. -/
def LegsFixed {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) : Prop :=
  (AlphY).realize χ.hom ≫ lact (PosEY) _ = (AlphY).realize χ.hom

/-- **An action of the comparison codes is by legs** (Lemma 15.17): it is the action of the points by `c` times the
legs of an actual chart `χ : H → W Wᵛ` crossing the right actions of the blocks, with the strands of the vacuum lifts
natural for its right leg, fixed by the position of the cell at its output, on a word `H` in the wire, whose left leg
commutes with the turned right actions of the blocks on `dᵛ` and whose realization carries its slot conjugates, `c` the
value of a nonzero element of the field, the opened words of the comparison codes being that of `H H`. -/
def ActsByLegs {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)
    (ρ : ∀ j, Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))
      ((Dt (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ℂ) :
    Prop :=
  ∃ (H : Detectors.Alpha.AWords (LObjY)) (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y (H ⊗ H)) (c : ℂ),
    (∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = c) ∧
    χ.hom ∈ (EActY).actual ∧ ρ = openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) ∧
      Y.LegsCrossBlocks χ ∧ Y.LegsNatural χ ∧ Y.LegsFixed χ ∧ cellWireWords Y H ∧ Y.LegsCrossBlocksL χ ∧
        ConjNatE (Y := Y) ((AlphY).realize χ.hom)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
