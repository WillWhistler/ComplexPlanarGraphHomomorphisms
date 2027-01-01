module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivValuesReadBackKit

/-!
# The parts of the values of the private expression read at the read-back tuple (Section 14.10; Lemma 14.43)

The four parts of the list of the values read by the oracle of the private expression (`privPlusDecoLenKP`,
`privDecoValsKP`, `privAfterValKP`, `privMembersKP`) are read at the record with the public tuple read back from the
private tuple (`readBackB`, the address of a copy kept by `readBackCopyB`): `privPlusDecoLenRBP`, `privDecoValsRBP`,
`privCopyValRBP`, `privMembersRBP`. The list of the values with these parts, at any decorated program of the length of
`privP0IKP`, prints at the converted tuple `fillTuple dflt srcs yP w` of an outcome of the run the values
`Record.privValues` at the public tuple `yP` (`valListP_readBack_outcome`). With these parts the premises of the data
of an entry of `D⁺` at a tuple hold at every outcome (`plusTupKitEntries_readBack`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Core SymPlGH.Bridge
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
  (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
      (plusGateFam X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))),
    ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)

section Route

variable (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X (routeTyping X)
    (kitExtra X (routeBlocks X) (routeBanks X)))
    ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
      (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
        (plusIslandTableI X (routeBlocks X) (routeBanks X))).letterOf x).val)
  (NT : NodeTables (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature)
  {period' : ℕ} (Cp : FramedCyclicPresentation D period') {W : RouteWireSystem X}

set_option quotPrecheck false
set_option hygiene false

/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
/-- The blocks of the route. -/
local notation "𝐁" => routeBlocks X
/-- The banks of the route. -/
local notation "𝐕" => routeBanks X
/-- The catalogue of the route kit. -/
local notation "𝐂𝐚" => plusCatalogue X (routeBlocks X) (routeBanks X)
/-- The data of the route kit. -/
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
/-- The evaluation data of the route kit. -/
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
/-- The record kit of the route. -/
local notation "𝐫𝐤" => recordKit X Cp.tagPeriod
/-- The core kinds of the island labels of the route. -/
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
/-- The private expansion. -/
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
      (plusIslandTableI X (routeBlocks X) (routeBanks X))
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
/-- The private variables of the public variables at the record kit of the route. -/
local notation "𝐯𝐏" => privVarKP X (routeBlocks X) (routeBanks X) (concreteCataloguePrograms X) (recordKit X Cp.tagPeriod)
  (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
/-- The forced labels of the sites at the record kit of the route. -/
local notation "𝐟𝐏" => privForcedKP X (routeBlocks X) (routeBanks X) (concreteCataloguePrograms X)
  (recordKit X Cp.tagPeriod) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
/-- The sites of the comparison of `D⁺` with its evaluation at a record. -/
local notation "𝐬𝐢𝐭𝐞𝐬" => siteFrom (𝐐).X (Record.tws (𝐂𝐚) (𝐫𝐤) r) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms)))
    (Record.plusD (𝐂𝐚) (𝐫𝐤) r)
    (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (Record.runStarts (𝐂𝐚) (𝐫𝐤) r) r).2
/-- The values read by the oracle of the private expression, as a program at the programs of the datum. -/
local notation "𝐋𝐯𝐏" => privValuesKP (concreteCataloguePrograms X) (kitEvalPrograms X 𝐁 𝐕 (concreteCataloguePrograms X))
  (datumKitPrograms X Cp.tagPeriod) (kitDecZP X 𝐁 𝐕 (concreteCataloguePrograms X)) (kitDecLP X 𝐁)
  (kitCloseLabelP X 𝐁 𝐕) (datumLetterOfP X) (datumLetterOfP_run X) (datumWlP X) 𝐯𝐏
  (routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) (plusLeafFP X) (plusIslandC X 𝐁 𝐕 NT).K 𝐗 (concTL X)
  (concHτ X) 𝐜𝐨𝐝𝐞 letterP letter_run
/-- The record with the public tuple read back from a private tuple, at the route kit. -/
local notation "𝐁𝐁" => readBackB 𝐯𝐏 𝐟𝐏 (𝐜𝐨𝐝𝐞 1)

/-- **The length of the decorated program of `D⁺` at private variables, read at the read-back tuple.** -/
abbrev privPlusDecoLenRBP :=
  (privPlusDecoLenKP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
    (datumWlP X) 𝐯𝐏).comp 𝐁𝐁

/-- **The values of the decorations of `D⁺`, read at the read-back tuple.** -/
abbrev privDecoValsRBP :=
  (privDecoValsKP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
    (datumLetterOfP_run X) (datumWlP X) (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞).comp 𝐁𝐁

/-- **The values of the copies, the strip nodes and the input nodes, read at the read-back tuple**, the address
kept. -/
abbrev privCopyValRBP :=
  (privAfterValKP (concreteCataloguePrograms X) (kitEvalPrograms X 𝐁 𝐕 (concreteCataloguePrograms X))
    (datumKitPrograms X Cp.tagPeriod) (kitDecZP X 𝐁 𝐕 (concreteCataloguePrograms X)) (kitDecLP X 𝐁)
    (kitCloseLabelP X 𝐁 𝐕) (datumLetterOfP X) (datumLetterOfP_run X) (datumWlP X) 𝐯𝐏
    (routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) (plusLeafFP X) (plusIslandC X 𝐁 𝐕 NT).K 𝐗
    (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 letterP letter_run).comp (readBackCopyB 𝐯𝐏 𝐟𝐏 (𝐜𝐨𝐝𝐞 1))

/-- **The members of the word nodes, read at the read-back tuple.** -/
abbrev privMembersRBP :=
  (privMembersKP (concreteCataloguePrograms X) (kitEvalPrograms X 𝐁 𝐕 (concreteCataloguePrograms X))
    (datumKitPrograms X Cp.tagPeriod) (kitDecZP X 𝐁 𝐕 (concreteCataloguePrograms X)) (kitDecLP X 𝐁)
    (kitCloseLabelP X 𝐁 𝐕) (datumLetterOfP X) (datumLetterOfP_run X) (datumWlP X) (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞).comp 𝐁𝐁

/-- The decorated program of the evaluation expression with the input references, as a program at the route kit. -/
local notation "𝐏𝟎𝐈" => privP0IKP (concreteCataloguePrograms X) (kitEvalPrograms X 𝐁 𝐕 (concreteCataloguePrograms X))
  (datumKitPrograms X Cp.tagPeriod) (kitDecZP X 𝐁 𝐕 (concreteCataloguePrograms X)) (kitDecLP X 𝐁)
  (kitCloseLabelP X 𝐁 𝐕) (datumLetterOfP X) (datumWlP X) 𝐯𝐏
  (routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) (plusLeafFP X) (plusIslandC X 𝐁 𝐕 NT).K

set_option maxHeartbeats 4000000 in
/-- **The list of the values with the parts read at the read-back tuple prints the values at the public tuple**
(Lemma 14.43): at an outcome of the run, at the converted tuple `fillTuple dflt srcs yP w` of a public tuple `yP` with
one value per variable of `D⁺` and the forced labels, the list of the values (`valListP`) at a decorated program
`posProgram` of the length of `privP0IKP` with the parts `privPlusDecoLenRBP`, `privDecoValsRBP`, `privCopyValRBP`,
`privMembersRBP` prints `Record.privValues` at `yP`. -/
theorem valListP_readBack_outcome (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) (dflt : Fin 𝐝) (yP w : List (Fin 𝐝))
    (hyl : yP.length = nVars (Record.plusD (𝐂𝐚) (𝐫𝐤) r)) (hForced : ForcedOK (𝐬𝐢𝐭𝐞𝐬).2 yP)
    (posProgram : Program (Record × List (Fin 𝐝)) DecoProgram
      (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝))) decoProgramBits)
    (hpos : ∀ ys, (posProgram.run (r, ys)).length = ((𝐏𝟎𝐈).run (r, ys)).length) :
    (valListP posProgram (privPlusDecoLenRBP X Cp) (privDecoValsRBP X Cp)
        (privCopyValRBP X letterP letter_run NT Cp) (privMembersRBP X Cp)).run
        (r, fillTuple dflt (𝐬𝐢𝐭𝐞𝐬).1 yP w) =
      Record.privValues (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (Record.runStarts (𝐂𝐚) (𝐫𝐤) r) (𝐗) (coreStripL 𝐤)
        (coreLeafL 𝐤) (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 (Record.privVarOf (𝐬𝐢𝐭𝐞𝐬).1) r yP := by
  obtain ⟨hinv, hp, hcl⟩ := outcome_record_facts X H x h
  have hof := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hp hcl
  have hf : r.faces ≠ [] := by rw [hcl.2.2.2]; exact List.cons_ne_nil _ _
  have hdec := detachedDecs_outcome_evalDecs H x h
  have hK := recordKit_detached_src_false X Cp.tagPeriod
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hp hcl
  have hB : (𝐁𝐁).run (r, fillTuple dflt (𝐬𝐢𝐭𝐞𝐬).1 yP w) = (r, yP) :=
    (readBackB_run _ _ _ r
      (fun v => privVarKP_run X (concreteCataloguePrograms X) (𝐫𝐤) (datumKitPrograms X Cp.tagPeriod)
        (datumLetterOfP X) (datumLetterOfP_run X) r hinv hf hof.2.1 hof.2.2.1 hK hdec hsP v)
      (privForcedKP_run X (concreteCataloguePrograms X) (𝐫𝐤) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
        (datumLetterOfP_run X) r hinv hf hof.2.1 hof.2.2.1 hK hdec hsP) _).trans
      (congrArg (Prod.mk r) (readBack_route X Cp H x h (𝐜𝐨𝐝𝐞 1) dflt yP w hyl hForced))
  have hP0 : ∀ ys ys' : List (Fin 𝐝), ((𝐏𝟎𝐈).run (r, ys)).length = ((𝐏𝟎𝐈).run (r, ys')).length := by
    intro ys ys'
    simp only [Program.comp_run, projectFirst_run]
  refine (valListP_comp_run posProgram _ _ _ _ (𝐁𝐁) (readBackCopyB 𝐯𝐏 𝐟𝐏 (𝐜𝐨𝐝𝐞 1)) _
    (fun hh => readBackCopyB_run _ _ _ hh _) ?_).trans ?_
  · exact (hpos _).trans ((hP0 _ yP).trans ((hpos yP).symm.trans
      (congrArg (fun p => (posProgram.run p).length) hB).symm))
  · exact (congrArg (valListP posProgram _ _ _ _).run hB).trans
      ((valListP_run_congr_pos posProgram _ _ _ _ (𝐏𝟎𝐈) (r, yP) (hpos yP)).trans
        (privValues_outcome X letterP letter_run NT H x h yP))

set_option maxHeartbeats 4000000 in
/-- **The premises of the data of an entry of `D⁺` at a tuple at an outcome of the run, with the values read at the
read-back tuple** (Lemma 14.43): `plusTupKitEntries_concrete` with the private variables read by `privVarKP`, the
parts of the values `privPlusDecoLenRBP`, `privDecoValsRBP`, `privCopyValRBP`, `privMembersRBP`, the default slot
`plusSlotDflt` and the bound one of the pass of the slots, at a tuple of the domain. -/
def plusTupKitEntries_readBack (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
    (z : Fin (evalClosedPs X H x h).length → Fin _) (hd : _) :=
  plusTupKitEntries_concrete X Γ k val hval letterP letter_run NT H x h 𝐯𝐏 (plusSlotDflt X) 1 le_rfl Cq finite
    (privPlusDecoLenRBP X Cp) (privDecoValsRBP X Cp)
    (privCopyValRBP X letterP letter_run NT Cp) (privMembersRBP X Cp) z hd

end Route

end SymPlGH.Paper.Section14Record
