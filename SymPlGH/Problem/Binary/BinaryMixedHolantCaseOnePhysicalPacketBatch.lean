module

public import SymPlGH.Problem.Binary.BinaryMixedHolantCaseOnePhysicalPacket
public import SymPlGH.Problem.Binary.BinaryLowDegreePhysicalComponentSeeds
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Paid batch of case-one physical component packets

The public edge list selects one numeric seed per physical component.
For each seed, the retained-word printer emits the exact tagged path
or cycle packet. The order of the selected seeds is preserved.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Problem SymPlGH.Bridge
open SymPlGH.Complexity.Structured

abbrev N_binaryMixedHolantCaseOnePhysicalPacketBatch := SymPlGH.natBitEncoding
abbrev NN_binaryMixedHolantCaseOnePhysicalPacketBatch := SymPlGH.prodBitEncoding N_binaryMixedHolantCaseOnePhysicalPacketBatch N_binaryMixedHolantCaseOnePhysicalPacketBatch
abbrev Edges_binaryMixedHolantCaseOnePhysicalPacketBatch := SymPlGH.listBitEncoding NN_binaryMixedHolantCaseOnePhysicalPacketBatch
abbrev Labels_binaryMixedHolantCaseOnePhysicalPacketBatch := SymPlGH.listBitEncoding N_binaryMixedHolantCaseOnePhysicalPacketBatch
abbrev P_binaryMixedHolantCaseOnePhysicalPacketBatch (E : ExactFieldPresentation) :=
  binaryMixedHolantValueCodec E

/-- Print the complete physical path/cycle roster from the public
mixed graph and its vertex labels. -/
noncomputable def binaryMixedCaseOnePhysicalComponentPacketsProgram
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster) :
    Program BinaryMixedHolantRaw
      (List (BinaryTransferComponentPacket (P_binaryMixedHolantCaseOnePhysicalPacketBatch E)))
      binaryMixedHolantRawBits
      (SymPlGH.listBitEncoding (binaryTransferComponentBits (P_binaryMixedHolantCaseOnePhysicalPacketBatch E))) := by
  let graph : Program _ _ binaryMixedHolantRawBits ghBits :=
    projectFirst ghBits Labels_binaryMixedHolantCaseOnePhysicalPacketBatch
  let edges : Program _ _ binaryMixedHolantRawBits Edges_binaryMixedHolantCaseOnePhysicalPacketBatch :=
    SymPlGH.Medial.numericIsingGraphEdgesProgram.comp
      (binaryMixedPublicGraphNumericProgram.comp graph)
  let seeds := binaryLowDegreePhysicalComponentSeedsProgram.comp edges
  exact (retainedWordRow
    (binaryMixedCaseOnePhysicalComponentPacketProgram E roster hcase)).comp
      ((Program.identity binaryMixedHolantRawBits).fanout seeds)

/-- The component packets program computes the component packets. -/
@[simp] theorem binaryMixedCaseOnePhysicalComponentPacketsProgram_run
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster)
    (raw : BinaryMixedHolantRaw) :
    (binaryMixedCaseOnePhysicalComponentPacketsProgram E roster hcase).run raw =
      (binaryLowDegreePhysicalComponentSeedsProgram.run
        raw.1.val.edges).map
        (fun seed =>
          (binaryMixedCaseOnePhysicalComponentPacketProgram
            E roster hcase).run (raw, seed)) := by
  simp [binaryMixedCaseOnePhysicalComponentPacketsProgram]
  rfl

end SymPlGH.GHStatement
