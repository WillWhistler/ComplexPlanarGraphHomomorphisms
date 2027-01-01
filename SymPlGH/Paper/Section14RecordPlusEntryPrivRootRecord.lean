module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootFields
public import SymPlGH.Paper.Section14RecordPlusEntryPrivLeafNodesKit

/-!
# The root facts of the data of the private entry at the closed record of an outcome (Lemma 14.37)

At the closed record of an outcome of the run the data of the private entry at a tuple (`privTupRecFast`) have the
evaluation expression of the record as their expression and its decorated program with the input references as their
decorated program (`privTupRec_c`, `privTupRec_P₀`), so their expression has the closed expansion of the evaluation
expression (`privTupRec_hE`) and its leaf tables are on the words of the leaves (`privTupRec_hLN`).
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

open SymPlGH.Evaluation.Odd.Record.EvenProg (TDBase tdBaseBits)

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


/-- The premises of the data of a private entry at a tuple at an outcome. -/
local notation "𝐏𝐑𝐄" => fun (H : Section14ConcreteParts X Cp W) (x : Input D) (r : Record) (root : ℕ)
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
    (z : Fin (evalClosedPs X H x h).length → Fin _) (hd : _) =>
    plusTupKitEntries_readBack X Γ k val hval letterP letter_run NT Cp H x h Cq finite z hd


/-- The evaluation programs of the route kit. -/
local notation "𝐄𝐏" => kitEvalPrograms X 𝐁 𝐕 (concreteCataloguePrograms X)
/-- The decoders of the route kit. -/
local notation "𝐝𝐙" => kitDecZP X 𝐁 𝐕 (concreteCataloguePrograms X)
/-- The decoder labels of the route kit. -/
local notation "𝐝𝐋" => kitDecLP X 𝐁
/-- The closure labels of the route kit. -/
local notation "𝐜𝐥𝐏" => kitCloseLabelP X 𝐁 𝐕
/-- The strip labels of the route. -/
local notation "𝐬𝐥𝐏" => routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel
/-- The private variables of the public variables of a record. -/
local notation "𝐯𝐨" => fun v => (𝐯𝐏).run (v, r)





/-- The private variables of the public variables of a record. -/
local notation "𝐯𝐨𝐫" => fun v => (𝐯𝐏).run (v, r)

variable (H : Section14ConcreteParts X Cp W) (Cq : FramedCyclicPresentation D period) (finite : Cq.HasFiniteRawType)
  (x : Input D) {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
  (z : Fin (evalClosedPs X H x h).length → Fin (textLabelCount (plusTDatum X 𝐑 𝐱)))
  (hd : (plusDomP (routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (plusCore X 𝐑 𝐱)) 𝐗 letterP letter_run (fun a => (plusRD X 𝐑 𝐱).readerCount a) 𝐜𝐨𝐝𝐞
    (fun k ρ => (plusTDatum X 𝐑 𝐱).LiftNatural (plusTD_laws X 𝐑 𝐱)
      (routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routePerm X) (plusCore X 𝐑 𝐱)).dim
      (routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routePerm X) (plusCore X 𝐑 𝐱)).σ
      ((routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routePerm X) (plusCore X 𝐑 𝐱)).passage (plusTD_laws X 𝐑 𝐱))
      (routeMat (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
      (plusTwist X 𝐑 𝐱) ρ k) (privKitED X NT (Cp := Cp))).run (r, List.ofFn z) = true)

set_option maxHeartbeats 4000000 in
/-- **The expression of the data at a tuple is the evaluation expression of the record.** -/
theorem privTupRec_c :
    privTupCF X letterP letter_run NT H x r root h Cq finite z hd =
      (Record.evalWith 𝐂𝐚 𝐄 𝐫𝐤 (Record.runStarts 𝐂𝐚 𝐫𝐤 r) r).2 := by
  show ((privKitED X NT (Cp := Cp)).run r).1 = _
  rw [privKitED_run X NT H x h]

set_option maxHeartbeats 4000000 in
/-- **The decorated program of the data at a tuple is the decorated program of the evaluation expression with the
input references.** -/
theorem privTupRec_P₀ :
    privTupP₀F X letterP letter_run NT H x r root h Cq finite z hd =
      Record.privP0I 𝐂𝐚 𝐄 (routeBlocks X).wl 𝐫𝐤 (Record.runStarts 𝐂𝐚 𝐫𝐤 r) (coreStripL 𝐤) (coreLeafL 𝐤) 𝐯𝐨𝐫 r := by
  show ((privKitED X NT (Cp := Cp)).run r).2 = _
  rw [privKitED_run X NT H x h]

set_option maxHeartbeats 4000000 in
/-- **The expression of the data at a tuple has the closed expansion of the evaluation expression of the record.** -/
theorem privTupRec_hE :
    CExpr.expandVars 𝐗 (eraseDecorated (privTupP₀F X letterP letter_run NT H x r root h Cq finite z hd))
      (privTupCF X letterP letter_run NT H x r root h Cq finite z hd) =
      some (⟨[], [], evalClosedE X H x h⟩, evalClosedPs X H x h) := by
  obtain ⟨hinv, hp, hcl⟩ := outcome_record_facts X H x h
  obtain ⟨hwt, hcov, -⟩ := outcome_facts 𝐂𝐚 𝐫𝐤 hinv hp hcl
  show CExpr.expandVars 𝐗 (eraseDecorated ((privKitED X NT (Cp := Cp)).run r).2) ((privKitED X NT (Cp := Cp)).run r).1 = _
  exact (rec_hexpP0 X 𝐁 𝐕 recordData (privKitED X NT (Cp := Cp)) (routeBlocks X).wl 𝐫𝐤 _ 𝐯𝐨𝐫 r rfl hwt hcov r
    (privKitED_run X NT H x h)).trans (evalClosed_spec X H x h)

set_option maxHeartbeats 4000000 in
/-- **The leaf tables of the expression of the data at a tuple are on the words of the leaves** (`kit_leafNodesAt`). -/
theorem privTupRec_hLN :
    LeafNodesAt (coreLeafL 𝐤) (plusIslandI_Zs X 𝐁)
      (eraseDecorated (privTupP₀F X letterP letter_run NT H x r root h Cq finite z hd))
      (privTupCF X letterP letter_run NT H x r root h Cq finite z hd) := by
  obtain ⟨hinv, hp, hcl⟩ := outcome_record_facts X H x h
  obtain ⟨hwt, hcov, -⟩ := outcome_facts 𝐂𝐚 𝐫𝐤 hinv hp hcl
  have hE := privTupRec_hE X letterP letter_run NT H Cq finite x h z hd
  have hws := rec_hws X 𝐁 𝐕 recordData (privKitED X NT (Cp := Cp)) (routeBlocks X).wl 𝐫𝐤 _ 𝐯𝐨𝐫 r rfl r
    (privKitED_run X NT H x h)
  rw [privTupRec_c X letterP letter_run NT H Cq finite x h z hd] at hE ⊢
  exact kit_leafNodesAt X 𝐁 𝐕 𝐫𝐤 r hcov (kit_oldWords X 𝐁 𝐕 r.program) (Record.exprLegs_inProgram 𝐫𝐤 r hwt)
    (Record.fwdOut 𝐂𝐚 𝐫𝐤 r) (Record.runStarts 𝐂𝐚 𝐫𝐤 r) _ hws (routeRail X) hE

end SymPlGH.Paper.Section14Record
