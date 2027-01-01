module

public import SymPlGH.Paper.Section14PlusWrapCrossChoose
public import SymPlGH.Paper.Section14RecordPlusEntryInclusionKit

/-! # Reading the crossing shape from its port -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record


open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite SymPlGH.Core SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]


private theorem colourLetter_side_ne :
    (concreteCat X).colourLetter false false ≠ (concreteCat X).colourLetter true false :=
  fun h => Bool.false_ne_true (colourAt_inj X (s' := false) (s := true) h)

theorem plusCrossShpOf_det (s : Bool) :
    plusCrossShpOf X (detPort (concreteCat X) s) = .det s := by
  cases s <;> simp [plusCrossShpOf,detPort,colourLetter_side_ne X]

theorem plusCrossShpOf_one (s : Bool) :
    plusCrossShpOf X (colourPair (concreteCat X) s) = .one s := by
  cases s <;> simp [plusCrossShpOf,detPort,colourPair,colourLetter_side_ne X]

theorem plusCrossShpOf_two (sR sL : Bool) :
    plusCrossShpOf X (colourPair (concreteCat X) sR ++ colourPair (concreteCat X) sL) = .two sR sL := by
  cases sR <;> cases sL <;>
    simp [plusCrossShpOf,detPort,colourPair,colourLetter_side_ne X,(colourLetter_side_ne X).symm]


end SymPlGH.Paper.Section14Record
