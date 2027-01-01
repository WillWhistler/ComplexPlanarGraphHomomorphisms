module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivValuesPrintedKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupEntriesConcrete
public import SymPlGH.Paper.Section14DecorationsConcrete

/-!
# The premises of the data of an entry of `D⁺` at a tuple with the printed values (Lemma 14.43)

At the matrix of the datum, at an input whose run has the outcome `(r, root)`, the private variables of the public
variables are read by `privVarKP` at the record kit of the route, and the values read by the oracle of the private
expression by `privValuesKP` at the programs of the datum: at the closed record `r` the program prints
`Record.privValues` at the sources of the sites of the comparison of `D⁺` with its evaluation
(`privValues_outcome`). The default slot of the walk is the first slot of a typed letter (`plusSlotDflt`), and the
bound of the pass of the slots is one. So the premises of the data of an entry of `D⁺` at a tuple hold at every
outcome with these programs (`plusTupKitEntries_values`), at a tuple of the domain.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Paper.Section14RecordKit SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Record.Direct.CoreProg (WPB)
open scoped BigOperators
open SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The default slot of the walk**: the first slot of the typed letter of the letter `(0, false)` at the unit lift. -/
def plusSlotDflt : Σ a : Fin (plusTDatum X (routeTyping X) (concExtra X)).letters,
    Fin ((plusTDatum X (routeTyping X) (concExtra X)).readerCount a) :=
  ⟨(concTL X).lo 1 ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (0, false)),
    ⟨0, plusTD_readerCount_posT X (routeTyping X) (concExtra X) _⟩⟩

variable (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
  (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
      (plusGateFam X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))),
    ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X (routeTyping X)
    (kitExtra X (routeBlocks X) (routeBanks X)))
    ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
      (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
        (plusIslandTableI X (routeBlocks X) (routeBanks X))).letterOf x).val)
  (NT : NodeTables (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature)
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X}

set_option quotPrecheck false
set_option hygiene false

/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
/-- The keys of the kit. -/
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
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
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
/-- The private variables of the public variables at the record kit of the route. -/
local notation "𝐯𝐏" => privVarKP X (routeBlocks X) (routeBanks X) (concreteCataloguePrograms X) (recordKit X Cp.tagPeriod)
  (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
/-- The sources of the variables of the evaluation expression of a record. -/
local notation "𝐬𝐫𝐜𝐬" => (siteFrom (𝐐).X (Record.tws (𝐂𝐚) (𝐫𝐤) r) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms)))
    (Record.plusD (𝐂𝐚) (𝐫𝐤) r)
    (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (Record.runStarts (𝐂𝐚) (𝐫𝐤) r) r).2).1
/-- The values read by the oracle of the private expression, as a program at the programs of the datum. -/
local notation "𝐋𝐯𝐏" => privValuesKP (concreteCataloguePrograms X) (kitEvalPrograms X 𝐁 𝐕 (concreteCataloguePrograms X))
  (datumKitPrograms X Cp.tagPeriod) (kitDecZP X 𝐁 𝐕 (concreteCataloguePrograms X)) (kitDecLP X 𝐁)
  (kitCloseLabelP X 𝐁 𝐕) (datumLetterOfP X) (datumLetterOfP_run X) (datumWlP X) 𝐯𝐏
  (routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) (plusLeafFP X) (plusIslandC X 𝐁 𝐕 NT).K 𝐗 (concTL X)
  (concHτ X) 𝐜𝐨𝐝𝐞 letterP letter_run

set_option maxHeartbeats 4000000 in
/-- **The program prints the values read by the oracle of the private expression at the closed record of an outcome
of the run**, its private variables the copies at the sources of the sites of the comparison of `D⁺` with its
evaluation. -/
theorem privValues_outcome (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (y : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))))) :
    (𝐋𝐯𝐏).run (r, y) =
      Record.privValues (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (Record.runStarts (𝐂𝐚) (𝐫𝐤) r) (𝐗) (coreStripL 𝐤)
        (coreLeafL 𝐤) (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 (Record.privVarOf 𝐬𝐫𝐜𝐬) r y := by
  obtain ⟨hinv, hp, hcl⟩ := outcome_record_facts X H x h
  have hof := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hp hcl
  have hf : r.faces ≠ [] := by rw [hcl.2.2.2]; exact List.cons_ne_nil _ _
  have hdec := detachedDecs_outcome_evalDecs H x h
  have hK := recordKit_detached_src_false X Cp.tagPeriod
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hp hcl
  have hold : (𝐂𝐚).OldWords r.program := kit_oldWords X 𝐁 𝐕 r.program
  have hinP := Record.exprLegs_inProgram (𝐫𝐤) r hof.1
  have hwin : LeafWindows (Cat := 𝐂𝐚) (Ev := 𝐄) (K := 𝐫𝐤) (coreStripL 𝐤) (coreLeafL 𝐤) (plusIslandC X 𝐁 𝐕 NT).K r :=
    kit_hleafWin X 𝐁 𝐕 NT (𝐫𝐤) r hof.2.1 hold hinP hdec (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r)
      (Record.runStarts (𝐂𝐚) (𝐫𝐤) r) _ ⟨[], (List.append_nil _).symm⟩
  exact privValuesKP_run (concreteCataloguePrograms X) (kitEvalPrograms X 𝐁 𝐕 (concreteCataloguePrograms X))
    (datumKitPrograms X Cp.tagPeriod) (kitDecZP X 𝐁 𝐕 (concreteCataloguePrograms X)) (kitDecLP X 𝐁)
    (kitCloseLabelP X 𝐁 𝐕) (datumLetterOfP X) (datumLetterOfP_run X) (datumWlP X) 𝐯𝐏
    (routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) (plusLeafFP X) (plusIslandC X 𝐁 𝐕 NT).K 𝐗
    (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 letterP letter_run (routeBlocks X).wl (datumWlP_run X) r hinv hf
    (plusCatalogue_wordsListed X 𝐁 𝐕 r.program) hold hof.2.1 hof.2.2.1 rfl hsP
    (kit_decZReads X 𝐁 𝐕 (concreteCataloguePrograms X) (𝐫𝐤) r)
    (kit_islandReads_nodes X (concreteCataloguePrograms X) (𝐫𝐤) r hof.2.1 hK hdec) _
    (fun v => privVarKP_run X (concreteCataloguePrograms X) (𝐫𝐤) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
      (datumLetterOfP_run X) r hinv hf hof.2.1 hof.2.2.1 hK hdec hsP v)
    (coreStripL 𝐤) (coreLeafL 𝐤) (routeStripLP_run (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) (plusLeafFP_run X)
    hwin y

set_option maxHeartbeats 4000000 in
/-- **The premises of the data of an entry of `D⁺` at a tuple at an outcome of the run, with the printed values**
(Lemma 14.43): `plusTupKitEntries_concrete` with the private variables read by `privVarKP`, the values read by the
oracle of the private expression printed by the parts of `privValuesKP` (`privValues_outcome`), the default slot
`plusSlotDflt` and the bound one of the pass of the slots, at a tuple of the domain. -/
def plusTupKitEntries_values (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
    (z : Fin (evalClosedPs X H x h).length → Fin _) (hd : _) :=
  plusTupKitEntries_concrete X Γ k val hval letterP letter_run NT H x h 𝐯𝐏 (plusSlotDflt X) 1 le_rfl Cq finite
    (privPlusDecoLenKP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
      (datumWlP X) 𝐯𝐏)
    (privDecoValsKP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
      (datumLetterOfP_run X) (datumWlP X) (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞)
    (privAfterValKP (concreteCataloguePrograms X) (kitEvalPrograms X 𝐁 𝐕 (concreteCataloguePrograms X))
      (datumKitPrograms X Cp.tagPeriod) (kitDecZP X 𝐁 𝐕 (concreteCataloguePrograms X)) (kitDecLP X 𝐁)
      (kitCloseLabelP X 𝐁 𝐕) (datumLetterOfP X) (datumLetterOfP_run X) (datumWlP X) 𝐯𝐏
      (routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) (plusLeafFP X) (plusIslandC X 𝐁 𝐕 NT).K 𝐗
      (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 letterP letter_run)
    (privMembersKP (concreteCataloguePrograms X) (kitEvalPrograms X 𝐁 𝐕 (concreteCataloguePrograms X))
      (datumKitPrograms X Cp.tagPeriod) (kitDecZP X 𝐁 𝐕 (concreteCataloguePrograms X)) (kitDecLP X 𝐁)
      (kitCloseLabelP X 𝐁 𝐕) (datumLetterOfP X) (datumLetterOfP_run X) (datumWlP X) (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞)
    z hd

end SymPlGH.Paper.Section14Record
