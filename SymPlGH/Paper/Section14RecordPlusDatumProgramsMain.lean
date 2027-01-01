module

public import SymPlGH.Paper.Section14RecordPlusDatumProgramsFixed
public import SymPlGH.Paper.Section14RecordPlusDatumProgramsFlat
public import SymPlGH.Paper.Section14RecordPlusDatumProgramsKit
public import SymPlGH.Paper.Section14RecordAssemblyConcrete

/-!
# The programs of the catalogue and of the kit at the matrix of the datum (Section 14.10; Lemma 14.37)

The expansion `D⁺` of a record is printed by a program from programs of its catalogue, of its kit and of the letters
of its datum. At the matrix of the datum these are `concreteCataloguePrograms` (the flattened program, the spelled
letters, the fixed tensors, the readouts, the inclusions, the sides, the maps `β`, the transport and the bank
letters, with the laws of the transport), `datumKitPrograms` (the letter of a wire, the items of the maps `β` and the
sources of the maps `φ_ψ`) and `datumLetterOfP` (the letters of the datum).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The programs of the catalogue of the expansion at the matrix of the datum.** -/
def concreteCataloguePrograms : (concreteCat X).Programs where
  flatLen := datumFlatLenP X
  flatLen_run := datumFlatLenP_run X
  flatAddr := datumFlatAddrP X
  flatAddr_run := datumFlatAddrP_run X
  wl := datumWlP X
  wl_run := datumWlP_run X
  fixed := datumFixedP X
  fixed_run := datumFixedP_run X
  readout := datumReadoutP X
  readout_run := datumReadoutP_run X
  readoutWire := datumReadoutWireP
  readoutWire_run := datumReadoutWireP_run X
  inclusion := datumInclusionP X
  inclusion_run := datumInclusionP_run X
  inclusionAdj := datumInclusionAdjP X
  inclusionAdj_run := datumInclusionAdjP_run X
  side := datumSideP X
  side_run := datumSideP_run X
  past := datumPastP X
  past_run := datumPastP_run X
  trNode := datumTrNodeP X
  trNode_run := datumTrNodeP_run X
  bank := datumBankP X
  bank_run := datumBankP_run X
  trW_nil := plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X)
  trW_append := plusCatalogue_trW_append X (routeBlocks X) (routeBanks X)
  trB := routeTrBound (routeKeyData X (routeTyping X))
  trW_size := plusCatalogue_trW_size X (routeBlocks X) (routeBanks X)
  letterOf := datumLetterOfP X
  letterOf_run := datumLetterOfP_run X

/-- **The letters of the datum of the expansion at the matrix of the datum**, by a machine. -/
theorem concreteLetterOfP_run (a : Letter) :
    (datumLetterOfP X).run a = ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf a).val :=
  datumLetterOfP_run X a

end SymPlGH.Paper.Section14Record
