module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSIsland
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootShapeAt

/-!
# The closures of the island cores of a covered record at the kit (Section 14.10)

The detached tree of a covered record evaluates at the kit to the bank wire of the inclusion of its source, which is a
bank wire of its side (`kitDetached_bank`, from `plusCatalogue_inclusion_bank`). So the label of the closure of every
island core of the record has the class of a closure label of the island data of `D⁺` (`kitDetached_closeL`), the
hypothesis of `privOccReadOI` and `privEvalShapeAt`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

/-- **The detached tree of a covered record evaluates at the kit to a bank wire of its side.** -/
theorem kitDetached_bank (K : RecordKit) (r : Record) (hcov : r.Covered (plusCatalogue X B V) K) {t : RTree} {w : ℕ}
    {sg : Bool × ℕ × GPTree} (hm : ENode.detached t w ∈ r.exprs)
    (hsg : evalDetached (plusCatalogue X B V) (kitEvalData X B V) K r.program t w = some sg) :
    sg.2.1 ∈ V.banks sg.1 := by
  obtain ⟨m, hsrc, hinc, -⟩ := hcov _ hm
  unfold evalDetached at hsg
  rw [hsrc] at hsg
  obtain rfl := Option.some.inj hsg
  exact plusCatalogue_inclusion_bank X B V hinc

/-- **The closure of every island core of a covered record at the kit has a closure label of the island data of
`D⁺`.** -/
theorem kitDetached_closeL (NT : NodeTables (plusRD X (routeTyping X) (kitExtra X B V)).signature) (K : RecordKit)
    (r : Record) (hcov : r.Covered (plusCatalogue X B V) K) :
    ∀ t w sg, ENode.detached t w ∈ r.exprs →
      evalDetached (plusCatalogue X B V) (kitEvalData X B V) K r.program t w = some sg →
      (plusIslandC X B V NT).closeL ((kitEvalData X B V).labCl sg.1 sg.2.1) = true :=
  fun _ _ _ hm hsg => plusIslandC_closeL_labCl X B V NT _ (kitDetached_bank X B V K r hcov hm hsg)

end SymPlGH.Paper.Section14Record
