module

public import SymPlGH.Paper.Section14PlusRotFill
public import SymPlGH.Paper.Section14RecordPlusEntryCouponOutputs

/-!
# The chosen slots of the disc are blocks of their kinds (Lemma 14.36, with Lemma 14.43)

Every kind index of the typed datum of the expansion has a block of legs: the slot permutation the block of the list
`1` (`kindBlocks_perm_one`), a reader the block of its first reader, every letter of the typed datum having a reader
(`plusTD_readerCount_posT`). So the tuple of the chosen blocks at the variables of the closed text of the disc
(`plusFillTuple`, from `chosenTuple` with prescribed codes `c₀`) has at every variable a block of its kind
(`plusFillTuple_blocks`), which is the condition `hfill` of E2 at the variables of the disc with no key of the
expansion.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Evaluation.Summation
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)

/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X R ex) (le_refl _) (plusTD_laws X R ex)

variable (X R ex) in
/-- **Every kind index has a block of legs**: the list `1` at the slot permutation, the first reader at a reader. -/
theorem plusKindBlocks_exists (κ : Fin ((plusTDatum X R ex).letters + 1)) :
    ∃ c b, (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex)) κ c = some b := by
  refine Fin.cases ?_ (fun a => ?_) κ
  · have h := kindBlocks_perm_one (plusTDatum X R ex) (le_refl _) (plusTD_laws X R ex)
      (textLabelCode (plusTDatum X R ex)) (κ := 0) rfl
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_, b, hb⟩
  · refine ⟨⟨0, textLabelCount_pos _⟩, ?_⟩
    rw [← Option.isSome_iff_exists]
    show ((𝐂𝐋).atomBlock (textLabelCode (plusTDatum X R ex)) (.reader a) ⟨0, textLabelCount_pos _⟩).isSome
    simp only [RecordCodeLegs.atomBlock, dif_pos (plusTD_readerCount_posT X R ex a)]
    rfl

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ}

/-- **The tuple of the chosen blocks at the variables of a closed text**: at each variable the block of the code
`c₀ v` of its kind where that code has a block, a block of its kind otherwise. -/
def plusFillTuple (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps))
    (c₀ : Fin ps.length → Option (Fin (textLabelCount (plusTDatum X R ex)))) (z₀ : Fin (plusTDatum X R ex).slotWidth) :
    plusTextTupleOf hE :=
  chosenTuple (w := fun v => (𝐂𝐋).kindWidth ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE v)).kindIndex)
    (fun v => (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
      ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE v)).kindIndex) c₀ z₀

/-- **The chosen tuple has at every variable a block of its kind** (the clause `hfill` of E2). -/
theorem plusFillTuple_blocks (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps))
    (c₀ : Fin ps.length → Option (Fin (textLabelCount (plusTDatum X R ex)))) (z₀ : Fin (plusTDatum X R ex).slotWidth)
    (v : Fin ps.length) :
    ∃ c', (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
        ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE v)).kindIndex c' =
      some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth hE) (plusFillTuple hE c₀ z₀) v) := by
  obtain ⟨c', hc'⟩ := chosenBlock_mem
    (w := fun v => (𝐂𝐋).kindWidth ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE v)).kindIndex)
    (fun v => (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
      ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE v)).kindIndex) c₀ z₀ v
    (plusKindBlocks_exists X R ex _)
  exact ⟨c', hc'.trans (congrArg some (blocksOf_chosenTuple _ c₀ z₀ v).symm)⟩

end SymPlGH.Paper.Section14Record
