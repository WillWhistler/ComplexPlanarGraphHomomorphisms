module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootFields
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootSiteCtx
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootRouteStarts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurnValuesRouteCases
public import SymPlGH.Paper.Section14RecordZstarGatePrivRoute
public import SymPlGH.Paper.Section14RecordZstarGateAddedFull
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootLiveKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootAssembly
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootVis
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootFit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupNodesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupRecordKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivLeafNodesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupEntriesRecord
public import SymPlGH.Paper.Section14RecordPlusEntryPrivOffZConcrete
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootPubFill
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootHitConcrete
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootSrc

/-!
# The root data of the private entry at the closed record of an outcome (Lemma 14.37)

At the closed record of an outcome of the run, the data of the private entry at a tuple of the domain inside the gate
of the carried positions have their root data (`privRoot_recD`): the reached leaves keep their selected parts with
port words of line letters (`privRoot_hvis`), the record is the root read of its full row and nonzero only at
consistent labellings, a consistent labelling is fixed by the tuple and the turns (`privRoot_huniq`), the turn oracle of
the tuple fits the expression over the word program of the decorated program (`kit_hfit`), and the labelling agreeing
with the tuple and the turns exists (`privRoot_hdef_kinds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)


section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐱" => concExtra X
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
set_option hygiene false in
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
set_option hygiene false in
local notation "𝐂𝐚" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐫𝐤" => recordKit X Cp.tagPeriod
set_option hygiene false in
local notation "𝐬𝐭" => Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X Cp.tagPeriod) r
set_option hygiene false in
local notation "𝐞𝐯" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).2
set_option hygiene false in
local notation "𝐰𝐬" => Record.tws (𝐂𝐚) (𝐫𝐤) r
set_option hygiene false in
local notation "𝐰𝐬𝐩" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).1
set_option hygiene false in
local notation "𝐃𝐩" => Record.plusD (𝐂𝐚) (𝐫𝐤) r
set_option hygiene false in
local notation "𝐒𝐒" => Record.SpecSite (𝐂𝐚) ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) (𝐫𝐤) (𝐄) r
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).1
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬𝐅" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).2
set_option hygiene false in
local notation "𝐲𝐩" => fillTuple dflt (𝐬𝐫𝐜𝐬) yP w
set_option hygiene false in
local notation "𝐭𝐮𝐫𝐧𝐬" => renameMembers (· + Record.publicM (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)
  (Record.plusTurnsR (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)
set_option hygiene false in
local notation "𝐏𝐩" => Record.plusP0R (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r
set_option hygiene false in
local notation "𝐍𝐩" => Record.publicN (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r
set_option hygiene false in
local notation "𝐥𝐞𝐚𝐟𝐏" => Record.publicLeaf (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (concTL X) (concHτ X)
  (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) r yP
set_option hygiene false in
local notation "𝐏𝐪" => Record.privP0I (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
  (Record.privVarOf (𝐬𝐫𝐜𝐬)) r
set_option hygiene false in
local notation "𝐕𝐪" => Record.privValues (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤))
  (concTL X) (concHτ X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r yP
set_option hygiene false in
local notation "𝐥𝐞𝐚𝐟𝐐" => leafOfList (concHτ X).act (concHτ X).mul (𝐕𝐪)
set_option hygiene false in
local notation "𝐭𝐮𝐫𝐧𝐬𝐪" => renameMembers (· + (𝐏𝐪).length)
  (privTurns (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) (routeRail X) (𝐂𝐚).transLabel (coreStripL (𝐤)) (coreLeafL (𝐤))
    (Record.privCopyBase (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
      (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
    (privDecoPrefix (Record.privPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
      (Record.privIsl (𝐂𝐚) (𝐄) (𝐫𝐤) r)).length (𝐞𝐯))
set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) (𝐰𝐬𝐩)
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬𝐩)
set_option hygiene false in
local notation "𝐥𝐢𝐟𝐭𝐬𝐪" => routeSlotLifts (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X)) (concTL X)
  (eraseDecorated (𝐏𝐪)) (𝐞𝐯)
set_option hygiene false in
local notation "𝐝𝐚𝐭𝐚" => turnDataL (concTL X) (𝐗).letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬𝐪) (𝐥𝐢𝐟𝐭𝐬𝐪) (𝐏𝐪) (𝐞𝐯) 0

set_option hygiene false in
local notation "𝐂𝐘" => prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))
set_option hygiene false in
local notation "𝐕𝐕" => (plusTDatum X 𝐑 𝐱).Perms ⋊[actHom (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul]
  Equiv.Perm 𝐕

set_option hygiene false in
local notation "𝐤𝐢𝐧𝐝" => fun j : ℕ => ((concTL X).liftKinds 1 e').getD j .unit
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge


open SymPlGH.Record.Direct.CompileProg (NB BB PB)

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

set_option hygiene false in
/-- The blocks of the route. -/
local notation "𝐁" => routeBlocks X
set_option hygiene false in
/-- The banks of the route. -/
local notation "𝐁𝐊" => routeBanks X
set_option hygiene false in
/-- The printer of the evaluation expression with its decorated program at the record kit. -/
local notation "𝐄𝐃" => privKitED X NT (Cp := Cp)
set_option hygiene false in
/-- The input of a pair of a record and a tuple. -/
local notation "𝐢𝐧" => projectFirst recordData (listBitEncoding (finBitEncoding 𝐝))
set_option hygiene false in
/-- The tokens of the printed expression at a tuple. -/
local notation "𝐭𝐨𝐤𝐏" => (edToksP (R₀ := plusRD X 𝐑 𝐱) 𝐄𝐃).comp 𝐢𝐧
set_option hygiene false in
/-- The printed decorated program at a tuple. -/
local notation "𝐩𝐝𝐏" => ((projectSecond compressBits decoProgramBits).comp 𝐄𝐃).comp 𝐢𝐧
set_option hygiene false in
/-- The word program of the printed decorated program at a tuple. -/
local notation "𝐰𝐬𝐏" => (edWsP (R₀ := plusRD X 𝐑 𝐱) 𝐄𝐃).comp 𝐢𝐧
set_option hygiene false in
/-- The length of the printed decorated program at a tuple. -/
local notation "𝐌𝐏" => (edLenP (R₀ := plusRD X 𝐑 𝐱) 𝐄𝐃).comp 𝐢𝐧
set_option hygiene false in
/-- The printed list of values at a tuple. -/
local notation "𝐋𝐯𝐏" => valListP 𝐩𝐝𝐏 pdP dvP cvP memP
set_option hygiene false in
/-- The oracle table of the record as a program. -/
local notation "𝐭𝐮𝐫𝐧𝐬𝐏" => privTurnsP (R₀ := plusRD X 𝐑 𝐱) ewP baseP (CutGraph.routeRailP X) (plusTrLabel X 𝐑)
  (routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) (plusLeafFP X) cbP (plusIslandC X 𝐁 𝐁𝐊 NT).K 𝐭𝐨𝐤𝐏
set_option hygiene false in
/-- The lifted letters of the route. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐱)
set_option hygiene false in
/-- The typed letters of the names of the route. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X 𝐑).names (routePerm X)
set_option hygiene false in
/-- The word program of the decorated program of the record. -/
local notation "𝐖𝐒" => eraseDecorated (𝐄𝐃.run r).2
set_option hygiene false in
/-- The typed decorated program of the record. -/
local notation "𝐏𝐓" => typedDecoProgram 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 (𝐄𝐃.run r).2
set_option hygiene false in
/-- The reading at the typed datum of the record and the tuple. -/
local notation "𝐃𝐓" => tdReading (marksReading (plusLo X 𝐑 𝐱) (plusSlot0 X 𝐁 𝐁𝐊)
    ((privTupMarksP X 𝐁 𝐁𝐊 recordData 𝐭𝐨𝐤𝐏).run (r, List.ofFn z)) (List.ofFn z) (privTupVals₀ X 𝐁 𝐁𝐊))
  (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱)
  (fun h => ((privTupVzP X 𝐁 𝐁𝐊 recordData 𝐋𝐯𝐏).run (r, List.ofFn z)).getD h 1)
  (𝐄𝐃.run r).2 (plusAct X 𝐑 𝐱)
  (fun i => ((privTupKappaP X 𝐁 𝐁𝐊 recordData letterP letter_run 𝐋𝐯𝐏 𝐭𝐨𝐤𝐏 𝐰𝐬𝐏 𝐩𝐝𝐏).run (r, List.ofFn z)).getD i 1)
set_option hygiene false in
/-- The turn oracle of the record and the tuple. -/
local notation "𝐎𝐫" => plusTupOr X 𝐑 𝐱 (plusIslandTableI X 𝐁 𝐁𝐊) (routeRail X) recordData 𝐄𝐃 𝐭𝐮𝐫𝐧𝐬𝐏
  (privTupTvP X 𝐁 𝐁𝐊 recordData 𝐋𝐯𝐏 𝐌𝐏) (plusLeafFP X) r (List.ofFn z)
set_option hygiene false in
/-- The island data of the kit. -/
local notation "𝐃𝐩𝐊" => plusIslandC X 𝐁 𝐁𝐊 NT
set_option hygiene false in
/-- The private variables of the public variables of the record. -/
local notation "𝐯𝐨𝐫" => fun v => (privVarKP X 𝐁 𝐁𝐊 (concreteCataloguePrograms X) (recordKit X Cp.tagPeriod)
  (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)).run (v, r)

set_option hygiene false in
/-- The typed datum of the expansion. -/
local notation "𝐑𝐓" => plusTDatum X 𝐑 𝐱
set_option hygiene false in
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐱).readerCount a
set_option hygiene false in
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
/-- The matrices of the coupons of the datum of the expansion. -/
local notation "𝐦𝐚𝐭" => routeMat (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The datum letters of the expansion are dual to their duals. -/
local notation "𝐡𝐝₀" => (plusCore X 𝐑 𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The word program of the data. -/
local notation "𝐖𝐝" => eraseDecorated Dt.P₀
set_option hygiene false in
/-- The typed decorated program of the data. -/
local notation "𝐏𝐓𝐝" => typedDecoProgram 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 Dt.P₁
set_option hygiene false in
/-- The reading at the typed datum of the data. -/
local notation "𝐃𝐓𝐝" => tdReading Dt.D₀ (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) Dt.vz
  Dt.P₁ (plusAct X 𝐑 𝐱) Dt.κ
set_option hygiene false in
/-- The permutations of the input words over the word program of the data. -/
local notation "𝐈𝐏𝐝" => inPC 𝐓𝐋𝐔 (𝐗) (𝐖𝐝)
set_option hygiene false in
/-- The permutations of the output words over the word program of the data. -/
local notation "𝐎𝐏𝐝" => outPC 𝐓𝐋𝐔 (𝐗) (𝐖𝐝)
set_option hygiene false in
/-- The table clause over the word program of the data. -/
local notation "𝐓𝐂𝐝" => privTabC X 𝐑 𝐱 (routeRail X) (plusIslandTableI X 𝐁 𝐁𝐊) (coreLeafL (𝐤)) (coreStripL (𝐤)) (𝐖𝐝)
  (d := 𝐝)
set_option hygiene false in
/-- The table output over the word program of the data. -/
local notation "𝐓𝐅𝐝" => privTabF X 𝐑 𝐱 (routeRail X) (plusIslandTableI X 𝐁 𝐁𝐊) (𝐖𝐝) (d := 𝐝)
set_option hygiene false in
/-- The permutations of the input words over the program of the evaluation expression. -/
local notation "𝐈𝐏₀" => inPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩)
set_option hygiene false in
/-- The permutations of the output words over the program of the evaluation expression. -/
local notation "𝐎𝐏₀" => outPC 𝐓𝐋𝐔 (𝐗) (𝐰𝐬𝐩)
set_option hygiene false in
/-- The table clause over the program of the evaluation expression. -/
local notation "𝐓𝐂₀" => privTabC X 𝐑 𝐱 (routeRail X) (plusIslandTableI X 𝐁 𝐁𝐊) (coreLeafL (𝐤)) (coreStripL (𝐤))
  (𝐰𝐬𝐩) (d := 𝐝)
set_option hygiene false in
/-- The table output over the program of the evaluation expression. -/
local notation "𝐓𝐅₀" => privTabF X 𝐑 𝐱 (routeRail X) (plusIslandTableI X 𝐁 𝐁𝐊) (𝐰𝐬𝐩) (d := 𝐝)
set_option hygiene false in
/-- The turn tuple of the oracle of the data at the root. -/
local notation "𝐎𝐓𝐝" => oracleTurns (readerCount_le_textLabelCount (𝐑𝐓)) (decoAlg (𝐏𝐓𝐝) (𝐃𝐓𝐝)) Dt.Or Dt.c 0
set_option hygiene false in
/-- The word coordinates of the root of the data. -/
local notation "𝐖𝐂𝐝" => wordCoords (𝐖𝐝) (𝐗) (turnCoords (𝐗) (𝐜𝐮) (𝐖𝐝)) Dt.c
set_option hygiene false in
/-- Consistency at the root lift. -/
local notation "𝐂𝐎𝐍𝐒" => (plusTDatum X 𝐑 𝐱).LiftConsistentNode (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
  ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (𝐦𝐚𝐭) (plusTwist X 𝐑 𝐱) (plusAct X 𝐑 𝐱) (𝐫𝐝) 1
set_option hygiene false in
/-- The untyped decorated input words of the transports of the data. -/
local notation "𝐈𝐍𝐏" => fun j => untypeSel (fun a => (plusRD X 𝐑 𝐱).readerCount a) (routeUntyped X 𝐑)
  (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (DecoSel.den (𝐏𝐓𝐝) (𝐃𝐓𝐝) (Dt.Ir j))

set_option hygiene false in
/-- The pair values of the values printed at the tuple. -/
local notation "𝐩𝐯" => pairValue (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul
  (leafBase (𝐋𝐯𝐏.run (r, List.ofFn z)).length)
  (leafOfList (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul (𝐋𝐯𝐏.run (r, List.ofFn z)))
set_option hygiene false in
/-- The node of the source word of a transport in the decorated program. -/
local notation "𝐣" => P0C.length + 5 * u + 4

/-- **The source chains of the transports of the evaluation expression** (the premise `hsrc` of `privRoot_hI₀`): at
every transport table, the letters of the source word of its node in the decorated program read the slot `0`, and
the source chains of the transport hold at the values printed at the tuple. -/
def PrivRootSrc {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (pdP : Program (Record × List (Fin 𝐝)) ℕ (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝))) NB)
    (dvP : Program (Record × List (Fin 𝐝)) (List 𝐕𝐕) (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (valB 𝐕𝐕)))
    (cvP : Program (ℕ × (Record × List (Fin 𝐝))) 𝐕𝐕
      (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))) (valB 𝐕𝐕))
    (memP : Program (Record × List (Fin 𝐝)) (List 𝐕𝐕) (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (valB 𝐕𝐕)))
    (z : Fin (evalClosedPs X H x h).length → Fin 𝐝) (P0C : DecoProgram) : Prop :=
  ∀ u o s t', (u, o, CExpr.table (plusTrLabel X 𝐑) s t') ∈ wordNodesFrom (𝐞𝐯) 0 0 →
    (∀ k (hk : k < ((𝐄𝐃.run r).2.word 𝐣).length), (((𝐄𝐃.run r).2.word 𝐣)[k]).2.1.2 = 0) ∧
    SrcChainsS (plusSlotTwist X 𝐑 𝐱) (𝐜𝐨𝐝𝐞) (𝐗) (𝐰𝐬𝐩) (𝐏𝐒) (𝐄𝐃.run r).2 𝐩𝐯 (plusSm X 𝐑 𝐱) (𝐜𝐮) (𝐓𝐓) (𝐞𝐯)
      (List.ofFn z) o 𝐣 (𝐋𝐯𝐏.run (r, List.ofFn z)).length

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- **The root data of the private entry at the closed record of an outcome, from the turns and the inputs**
(Lemma 14.37): data at a tuple of the domain whose expression, decorated programs, reading and oracles are those
printed at the record (`hc` … `hIsl`), at a tuple passing the gate of the carried positions (`hzs`), have the root
data, given the values printed at the public tuple (`hLv`), the conditions of the walk at the blocks and the outputs
(`hQb`, `hOI`) and the input oracle of the data (`hins`, `hIr`); the source chains of the transports
(`route_srcInputs`) put the inputs of the transports at the letters of their sources (`privRoot_hI₀`). -/
theorem privRoot_recD {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D) {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {islP tabOP itok closeL localL s₀ KT Cw ew BaseP}
    (ewP : Program (Record × List (Fin 𝐝)) WordProgram (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding wordNodeBits))
    (baseP : Program (Record × List (Fin 𝐝)) ℕ (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝))) NB)
    (cbP : Program (ℕ × (Record × List (Fin 𝐝))) ℕ
      (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))) NB)
    (pdP : Program (Record × List (Fin 𝐝)) ℕ (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝))) NB)
    (dvP : Program (Record × List (Fin 𝐝)) (List 𝐕𝐕) (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (valB 𝐕𝐕)))
    (cvP : Program (ℕ × (Record × List (Fin 𝐝))) 𝐕𝐕
      (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))) (valB 𝐕𝐕))
    (memP : Program (Record × List (Fin 𝐝)) (List 𝐕𝐕) (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (valB 𝐕𝐕)))
    (z : Fin (evalClosedPs X H x h).length → Fin 𝐝) (dflt : Fin 𝐝) (a₀ : Fin (𝐐).R.letters)
    (hzs : (privZstarI X H a₀ dflt).run (x, List.ofFn z) = true)
    (hwsP : ewP.run (r, List.ofFn z) = Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r)
    (hbase : baseP.run (r, List.ofFn z) = (privDecoPrefix (Record.privPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) 𝐯𝐨𝐫 r)
      (Record.privIsl (𝐂𝐚) (𝐄) (𝐫𝐤) r)).length)
    (hcb : ∀ off, cbP.run (off, (r, List.ofFn z)) =
      Record.privCopyBase (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤)) 𝐯𝐨𝐫 r off)
    (hd : (plusDomP 𝐓𝐋𝐔 (𝐗) letterP letter_run (fun a => (plusRD X 𝐑 𝐱).readerCount a) (𝐜𝐨𝐝𝐞)
      (fun k ρ => (plusTDatum X 𝐑 𝐱).LiftNatural (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
        ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱))
        (routeMat (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
        (plusTwist X 𝐑 𝐱) ρ k) 𝐄𝐃).run (r, List.ofFn z) = true)
    (Dt : PrivTupKit X 𝐁 𝐁𝐊 (plusGateFam X 𝐑 𝐱) Γ k val hval recordData (fun r => eraseDecorated (𝐄𝐃.run r).2)
      (fun r => (𝐄𝐃.run r).1) 𝐄𝐃 letterP letter_run islP tabOP itok closeL localL s₀ KT Cw ew BaseP r
      (List.ofFn z))
    (hc : Dt.c = (𝐄𝐃.run r).1) (hP₀ : Dt.P₀ = (𝐄𝐃.run r).2) (hP₁ : Dt.P₁ = (𝐄𝐃.run r).2)
    (hD₀ : Dt.D₀ = marksReading (plusLo X 𝐑 𝐱) (plusSlot0 X 𝐁 𝐁𝐊)
      ((privTupMarksP X 𝐁 𝐁𝐊 recordData 𝐭𝐨𝐤𝐏).run (r, List.ofFn z)) (List.ofFn z) (privTupVals₀ X 𝐁 𝐁𝐊))
    (hvz : Dt.vz = fun h => ((privTupVzP X 𝐁 𝐁𝐊 recordData 𝐋𝐯𝐏).run (r, List.ofFn z)).getD h 1)
    (hκ : Dt.κ = fun i =>
      ((privTupKappaP X 𝐁 𝐁𝐊 recordData letterP letter_run 𝐋𝐯𝐏 𝐭𝐨𝐤𝐏 𝐰𝐬𝐏 𝐩𝐝𝐏).run (r, List.ofFn z)).getD i 1)
    (hOr : Dt.Or = 𝐎𝐫)
    (hQr : ∀ (g : CExpr (plusRD X 𝐑 𝐱).signature) (σ : DecoSel (plusTDatum X 𝐑 𝐱) (plusTDatum X 𝐑 𝐱).Perms),
      Dt.Qr g σ = (StripPairW 𝐖𝐒 (𝐃𝐩𝐊).stripL g (DecoSel.den 𝐏𝐓 𝐃𝐓 σ) ∧
        StripRefAt 𝐖𝐒 𝐏𝐓 (fun y => routeUntyped X 𝐑 (𝐃𝐓.lo y)) (𝐃𝐩𝐊).stripL (𝐃𝐩𝐊).stripOf g σ))
    (hIsl : Dt.isIslandC = isIslandC (coreCloseL (𝐤)))
    (hLv : ∀ yP w : List (Fin 𝐝), yP.length = nVars (𝐃𝐩) → ForcedOK (𝐬𝐫𝐜𝐬𝐅) yP →
      (𝐋𝐯𝐏).run (r, fillTuple dflt (𝐬𝐫𝐜𝐬) yP w) = Record.privValues (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤)
        (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤)) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r yP)
    (hQb : ∀ (t : CExpr (plusRD X 𝐑 𝐱).signature) (y : List (Fin 𝐝)) (off : ℕ) (ρ : Equiv.Perm 𝐕), Dt.Qb t y off ρ →
      privQb (𝐃𝐩𝐊) (𝐫𝐝) (plusAct X 𝐑 𝐱) (𝐏𝐓𝐝) (𝐃𝐓𝐝) (𝐡𝐝₀) (𝐖𝐝) (plusTrLabel X 𝐑)
        (readerCount_le_textLabelCount (𝐑𝐓)) (𝐜𝐨𝐝𝐞) (plusTwist X 𝐑 𝐱) (plusTD X 𝐑 𝐱).lo 𝐭𝐥 (plusReaders_le X 𝐑 𝐱)
        (turnCoords (𝐗) (𝐜𝐮) (𝐖𝐝)) Dt.Or Dt.Ir t y off ρ)
    (hOI : ∀ (s : CExpr (plusRD X 𝐑 𝐱).signature) (y : List (Fin 𝐝)) (off : ℕ) (ρ : Equiv.Perm 𝐕)
      (σ : (liftSelReliftTD (plusLo X 𝐑 𝐱) 𝐭𝐥 (plusTD X 𝐑 𝐱).lo (plusSlotTwist X 𝐑 𝐱) Dt.P₁ Dt.D₀
        (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) Dt.vz Dt.κ (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm)
        (plusUntyped_loT X 𝐑 𝐱) (plusWord_hlo X 𝐑 𝐱) (plusWord_hdual X 𝐑 𝐱) (plusWord_hmate X 𝐑 𝐱)
        (plusActsOnSorts X 𝐑 𝐱)).Sel),
      TDOutOK 𝐓𝐋𝐔 (𝐫𝐝) (𝐡𝐫) (routeUntyped X 𝐑) (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (plusAct X 𝐑 𝐱)
        (𝐏𝐓𝐝) (𝐃𝐓𝐝) (plusUntyped_loT X 𝐑 𝐱) (plusActsOnSorts X 𝐑 𝐱)
        (refCons_typed 𝐓𝐋𝐔 (routeUntyped X 𝐑) (plusLo X 𝐑 𝐱) 𝐭𝐥 Dt.P₁ (𝐃𝐓𝐝) (plusWord_hmate X 𝐑 𝐱)
          (plusWord_hdual X 𝐑 𝐱) (hlo := fun x l => plusWord_hlo X 𝐑 𝐱 x l) (plusUntyped_loT X 𝐑 𝐱))
        (plusLo X 𝐑 𝐱) Dt.P₁
        (untypeSel_den_retypeRef (plusLo X 𝐑 𝐱) 𝐭𝐥 (plusTD X 𝐑 𝐱).lo (plusSlotTwist X 𝐑 𝐱) Dt.P₁ Dt.D₀
          (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) Dt.vz Dt.κ
          (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (plusUntyped_loT X 𝐑 𝐱) (plusWord_hlo X 𝐑 𝐱)
          (plusWord_hdual X 𝐑 𝐱))
        (𝐗) (𝐖𝐝) (𝐎𝐏𝐝)
        (fun (s : CExpr (plusRD X 𝐑 𝐱).signature) (y : List (Fin 𝐝)) (off : ℕ) (ρ : Equiv.Perm 𝐕) =>
          Dt.Qn s y off ρ ∧ isStripT (coreStripL (𝐤)) (plusTrLabel X 𝐑) s = false ∧ TDLeafOK (plusTrLabel X 𝐑) s)
        Dt.Qo s y off ρ σ → Dt.OI s y off ρ σ)
    (insP : Program (Record × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (hins : insP.run (r, List.ofFn z) = inTurns (eraseDecorated
        (Record.privP0C (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤)) 𝐯𝐨𝐫 r))
      (plusTrLabel X 𝐑) (Record.privP0C (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤)) 𝐯𝐨𝐫 r).length (𝐞𝐯))
    (hIr : Dt.Ir = plusTupIr X 𝐑 𝐱 (plusIslandTableI X 𝐁 𝐁𝐊) (routeRail X) recordData 𝐄𝐃 insP
      (inputsIvP (cb := recordData)) r (List.ofFn z)) :
    PrivRootKit X 𝐁 𝐁𝐊 (plusGateFam X 𝐑 𝐱) Γ k val hval recordData (fun r => eraseDecorated (𝐄𝐃.run r).2)
      (fun r => (𝐄𝐃.run r).1) 𝐄𝐃 letterP letter_run islP tabOP itok closeL localL s₀ KT Cw ew BaseP r
      (E := evalClosedE X H x h) z Dt := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  obtain ⟨hwt, hcov, -, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hold := kit_oldWords X 𝐁 𝐁𝐊 r.program
  have hinP := Record.exprLegs_inProgram (𝐫𝐤) r hwt
  have hdec := detachedDecs_outcome_evalDecs H x h
  have hflat : (𝐂𝐚).flat r.program = flatD (routeBlocks X).wl r.program := rfl
  have hrun := privKitED_run X NT H x h
  have hY := route_privStripWords X H h
  have hE₀ : CExpr.expandVars (𝐗) 𝐖𝐒 (𝐄𝐃.run r).1 = some (⟨[], [], evalClosedE X H x h⟩, evalClosedPs X H x h) :=
    rec_hE₀ (X := X) (B := 𝐁) (V := 𝐁𝐊) (cb := recordData) (exprDecoP := 𝐄𝐃) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) 𝐯𝐨𝐫 r
      hflat hwt hcov r hrun (evalClosed_spec X H x h)
  have hEW : CExpr.expandVars (𝐗) (eraseDecorated Dt.P₀) Dt.c =
      some (⟨[], [], evalClosedE X H x h⟩, evalClosedPs X H x h) := by
    rw [hP₀, hc]; exact hE₀
  have htok : 𝐭𝐨𝐤𝐏.run (r, List.ofFn z) = (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).2.tokens := by
    have h1 := congrArg (fun p : CExpr (plusRD X 𝐑 𝐱).signature × DecoProgram => p.1.tokens) hrun
    simp only [edToksP, Program.comp_run, projectFirst_run, EvenProg.tokensP_run]
    exact h1
  have hturnsR := rec_turnsP (X := X) (B := 𝐁) (V := 𝐁𝐊) (cb := recordData) NT (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) 𝐯𝐨𝐫 r
    hcov hold hinP hdec ewP baseP (CutGraph.routeRailP X) (routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel)
    (plusLeafFP X) cbP 𝐭𝐨𝐤𝐏 r (List.ofFn z) hwsP hbase (CutGraph.routeRailProgram_run X)
    (routeStripLP_run (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) (plusLeafFP_run X) hcb htok
  have hP0 := rec_hP0 (X := X) (B := 𝐁) (V := 𝐁𝐊) (cb := recordData) (exprDecoP := 𝐄𝐃) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭)
    𝐯𝐨𝐫 r r hrun
  have hturns := rec_hturns (X := X) (B := 𝐁) (V := 𝐁𝐊) (cb := recordData) (exprDecoP := 𝐄𝐃) 𝐭𝐮𝐫𝐧𝐬𝐏
    (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) 𝐯𝐨𝐫 r r (List.ofFn z) hrun hturnsR
  have hPd := eraseDecorated_privPd (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) 𝐯𝐨𝐫 r hflat
  have hports := rec_hports (X := X) (B := 𝐁) (V := 𝐁𝐊) (cb := recordData) (exprDecoP := 𝐄𝐃) (𝐫𝐤) (𝐬𝐭) r hcov hwt r
    hrun
  have hlp := rec_hlp (X := X) (B := 𝐁) (V := 𝐁𝐊) (cb := recordData) (exprDecoP := 𝐄𝐃) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭)
    𝐯𝐨𝐫 r r hY hrun
  have hfit0 := kit_hfit X 𝐁 𝐁𝐊 recordData 𝐄𝐃 NT (plusSlot0 X 𝐁 𝐁𝐊) (privTupVzP X 𝐁 𝐁𝐊 recordData 𝐋𝐯𝐏)
    (privTupKappaP X 𝐁 𝐁𝐊 recordData letterP letter_run 𝐋𝐯𝐏 𝐭𝐨𝐤𝐏 𝐰𝐬𝐏 𝐩𝐝𝐏) (privTupMarksP X 𝐁 𝐁𝐊 recordData 𝐭𝐨𝐤𝐏)
    𝐭𝐮𝐫𝐧𝐬𝐏 𝐭𝐮𝐫𝐧𝐬𝐏 (privTupTvP X 𝐁 𝐁𝐊 recordData 𝐋𝐯𝐏 𝐌𝐏) (privTupTvP X 𝐁 𝐁𝐊 recordData 𝐋𝐯𝐏 𝐌𝐏) (plusLeafFP X)
    (plusLeafFP_run X) (privTupVals₀ X 𝐁 𝐁𝐊) r (List.ofFn z) (plusSlot0_val X 𝐁 𝐁𝐊) _ _ _ _ _ hP0 hturns hPd hports
    hlp hE₀
  have hkind := kit_hkind X 𝐁 𝐁𝐊 recordData 𝐄𝐃 𝐭𝐮𝐫𝐧𝐬𝐏 r (List.ofFn z) _ _ _ _ _ hP0 hturns hPd hports hlp hE₀
  have hz := (plusDomP_run 𝐓𝐋𝐔 (𝐗) letterP letter_run (fun a => (plusRD X 𝐑 𝐱).readerCount a) (𝐜𝐨𝐝𝐞) _ 𝐄𝐃 r
    (List.ofFn z)).mp hd
  obtain ⟨ℓ₀, hc₀, hy₀, hw₀⟩ := privRoot_hdef_kinds X 𝐑 𝐱 (routeRail X) (plusIslandTableI X 𝐁 𝐁𝐊) 𝐖𝐒 (𝐄𝐃.run r).2
    (𝐭𝐮𝐫𝐧𝐬𝐏.run (r, List.ofFn z)) (fun k => ((privTupTvP X 𝐁 𝐁𝐊 recordData 𝐋𝐯𝐏 𝐌𝐏).run (r, List.ofFn z)).getD k 1)
    (fun l => (plusLeafFP X).run l) (𝐄𝐃.run r).1 𝐭𝐥 (plusTD X 𝐑 𝐱).lo 𝐃𝐓 rfl hE₀ hkind z hz
  -- the turns of the oracle are the flow of chains reaching every carrier, over the evaluation program
  have hc1 : (𝐄𝐃.run r).1 = 𝐞𝐯 := by rw [hrun]
  have hRR : ReadsRange (𝐞𝐯) (List.ofFn z) := by
    have h1 := readsRange_of_agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) (𝐗) 𝐖𝐒 hE₀ ℓ₀ (List.ofFn z) hy₀
    rw [hc1] at h1
    exact h1
  have hK := recordKit_detached_src_false X Cp.tagPeriod
  have hf : r.faces ≠ [] := by rw [hcl.2.2.2]; exact List.cons_ne_nil _ _
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hplus hcl
  have hroot' := (outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl).2.2.1
  have hvo : 𝐯𝐨𝐫 = Record.privVarOf (𝐬𝐫𝐜𝐬) := funext fun v =>
    privVarKP_run X (concreteCataloguePrograms X) (𝐫𝐤) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
      (datumLetterOfP_run X) r hinv hf hcov hroot' hK hdec hsP v
  have hrun' := hrun
  rw [hvo] at hrun'
  have hturnsR' := hturnsR
  rw [hvo] at hturnsR'
  obtain ⟨⟨hyl, hForced, hfill, hyC⟩, -⟩ := privPubFill_facts X H h dflt (List.ofFn z) hRR
  obtain ⟨Kc, hKL, hKR, hHO, hStrip, hMc, hS, hKt, hsegS, hhole, hSC⟩ := privSiteCtx_route X H h
    (plusTypedImage X 𝐑 𝐱) (plusTD_laws X 𝐑 𝐱) (fun _ _ _ s => s) (fun _ => false) dflt _
    (List.ofFn z) hyl hForced
  have hM : 𝐌𝐏.run (r, List.ofFn z) = (Record.privP0I (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤))
      (coreLeafL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r).length := by
    have h1 := congrArg (fun p : CExpr (plusRD X 𝐑 𝐱).signature × DecoProgram => p.2.length) hrun'
    simp only [edLenP, Program.comp_run, projectFirst_run, CoreProg.lengthProgram_run]
    exact h1
  have hws' : 𝐰𝐬𝐏.run (r, List.ofFn z) = eraseDecorated (Record.privP0I (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭)
      (coreStripL (𝐤)) (coreLeafL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r) := by
    have h1 := congrArg (fun p : CExpr (plusRD X 𝐑 𝐱).signature × DecoProgram => eraseDecorated p.2) hrun'
    simp only [edWsP, Program.comp_run, projectFirst_run, CompileProg.eraseProgram_run]
    exact h1
  have hpd' : 𝐩𝐝𝐏.run (r, List.ofFn z) = Record.privP0I (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭)
      (coreStripL (𝐤)) (coreLeafL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r := by
    have h1 := congrArg (fun p : CExpr (plusRD X 𝐑 𝐱).signature × DecoProgram => p.2) hrun'
    simp only [Program.comp_run, projectFirst_run, projectSecond_run]
    exact h1
  have hw : ∀ j, (𝐬𝐫𝐜𝐬)[j]? = some none → RangeAt (𝐞𝐯) (List.ofFn z) j := by
    intro j hj
    obtain ⟨-, htl⟩ := privPubFill_facts X H h dflt (List.ofFn z) hRR
    refine rangeAt_of_readsRange hRR ?_
    rw [← hRR.1, htl]
    exact (List.getElem?_eq_some_iff.mp hj).1
  have ht := privTurnValues_route_cases X H h dflt _ (List.ofFn z) hyl hyC recordData 𝐄𝐃
    letterP letter_run 𝐋𝐯𝐏 𝐌𝐏 𝐭𝐨𝐤𝐏 𝐰𝐬𝐏 𝐩𝐝𝐏 𝐭𝐮𝐫𝐧𝐬𝐏 (plusLeafFP X) (plusLeafFP_run X) (privTupVals₀ X 𝐁 𝐁𝐊) r hrun'
    (by rw [hfill]; exact hturnsR') (hLv _ _ hyl hForced) (by rw [hfill]; exact hM) (by rw [hfill]; exact htok)
    (by rw [hfill]; exact hws') (by rw [hfill]; exact hpd') hY NT (evalClosed_spec X H x h) hForced (fun _ _ _ s => s) (fun _ => false)
    Kc hKL hKR hHO hStrip hMc _ hsegS hhole hS hKt hw
    (wc := wordCoords (𝐰𝐬𝐩) (𝐗) (turnCoords (𝐗) (𝐜𝐮) (𝐰𝐬𝐩)) (𝐞𝐯)) rfl
  obtain ⟨Kc', -, hKR', Ch, hCh, hvar, hO, hcar⟩ := privRoot_hO_route_starts X H (𝐰𝐬𝐩) h rfl (plusTypedImage X 𝐑 𝐱)
    (plusTD_laws X 𝐑 𝐱) (fun _ _ _ s => s) (fun _ => false) dflt _ (List.ofFn z) hyl hForced
    (evalClosed_spec X H x h) (fun m => turnLit_privTurns _ _ _ _ _ _ _ _ _ _ _ _ _ m) rfl _
    (fun m => turnRefOK_true _ m) ht NT _ (plusLo X 𝐑 𝐱 (0, false)) hyC (fun _ => rfl) (fun _ => rfl)
  rw [hKR', hfill] at hO
  rw [hKR'] at hCh hvar hcar
  rw [hfill] at hcar
  have hLN := kit_leafNodesAt X 𝐁 𝐁𝐊 (𝐫𝐤) r hcov hold hinP (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭) (𝐰𝐬𝐩)
    ⟨[], (List.append_nil _).symm⟩ (routeRail X) (evalClosed_spec X H x h)
  have hP := privTablesPassL_kit (routeRail X) (𝐰𝐬𝐩) (d := 𝐝) (fun _ => false) (𝐞𝐯) (evalClosed_spec X H x h) hLN
  have hl0 := privRoot_hlive X 𝐁 𝐁𝐊 (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) (𝐰𝐬𝐩) (evalClosed_spec X H x h) hP Ch hCh hvar
    (List.ofFn z) (readerCount_le_textLabelCount _) _ _ hO
  obtain ⟨m, hm⟩ := rec_hws (X := X) (B := 𝐁) (V := 𝐁𝐊) (cb := recordData) (exprDecoP := 𝐄𝐃) (routeBlocks X).wl
    (𝐫𝐤) (𝐬𝐭) 𝐯𝐨𝐫 r hflat r hrun
  have hports' := Record.evalWith_portsBelow_kit X 𝐁 𝐁𝐊 (𝐫𝐤) (𝐬𝐭) r hwt hcov
  have hwc : wordCoords 𝐖𝐒 (𝐗) (turnCoords (𝐗) (𝐜𝐮) 𝐖𝐒) (𝐞𝐯) =
      wordCoords (𝐰𝐬𝐩) (𝐗) (turnCoords (𝐗) (𝐜𝐮) (𝐰𝐬𝐩)) (𝐞𝐯) := by
    rw [hm]
    exact wordCoords_append (𝐗) _ m (turnCoords_append (𝐗) (𝐜𝐮) _ m) _ hports'
  have hQ : Dt.Qr = fun (g : CExpr (plusRD X 𝐑 𝐱).signature)
      (σ : DecoSel (plusTDatum X 𝐑 𝐱) (plusTDatum X 𝐑 𝐱).Perms) =>
      (StripPairW 𝐖𝐒 (𝐃𝐩𝐊).stripL g (DecoSel.den 𝐏𝐓 𝐃𝐓 σ) ∧
        StripRefAt 𝐖𝐒 𝐏𝐓 (fun y => routeUntyped X 𝐑 (𝐃𝐓.lo y)) (𝐃𝐩𝐊).stripL (𝐃𝐩𝐊).stripOf g σ) :=
    funext fun g => funext fun σ => hQr g σ
  -- the oracle fits, its turns are reached and read by every labelling with a nonzero record
  have hfitD : OracleFits (turnCoords (𝐗) (𝐜𝐮) (𝐖𝐝)) (decoAlg (𝐏𝐓𝐝) (𝐃𝐓𝐝)) Dt.Or Dt.Qr Dt.c 0 := by
    rw [hQ, hOr, hc, hP₀, hP₁, hD₀, hvz, hκ]
    exact hfit0
  have hdefD : ∃ ℓ, (𝐂𝐎𝐍𝐒) (evalClosedE X H x h) ℓ ∧
      Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) (evalClosedE X H x h) ℓ (evalClosedPs X H x h) (List.ofFn z) ∧
      Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) (evalClosedE X H x h) ℓ (𝐖𝐂𝐝) (𝐎𝐓𝐝) := by
    rw [hOr, hc, hP₀, hP₁, hD₀, hvz, hκ]
    exact ⟨ℓ₀, hc₀, hy₀, hw₀⟩
  -- the gate makes the turns of the oracle compatible with the tuple, over the evaluation program
  have hR : ReadsRange (𝐃𝐩) (pubFill dflt (𝐬𝐫𝐜𝐬) (𝐬𝐫𝐜𝐬𝐅) (List.ofFn z)) := by
    refine ⟨hyl, fun i a hi => ?_⟩
    obtain ⟨yv, hyv, hlt⟩ := hyC i a hi
    rw [hyv]
    exact hlt
  have hwP : ∀ j, (𝐬𝐫𝐜𝐬)[j]? = some none → (List.ofFn z)[j]? = some (pvClosed (𝐂𝐚) (𝐫𝐤) r (concTL X) (concHτ X)
      (𝐜𝐨𝐝𝐞) a₀ dflt (pubFill dflt (𝐬𝐫𝐜𝐬) (𝐬𝐫𝐜𝐬𝐅) (List.ofFn z)) (addedRank (𝐬𝐫𝐜𝐬) j)) :=
    (privZstarI_run X H a₀ dflt x h (List.ofFn z)).mp hzs
  have hseg := route_hseg X H (𝐰𝐬𝐩) h rfl (fun _ _ _ s => s) (fun _ => false) dflt _ (List.ofFn z) hyl hForced
    (Option.isSome_iff_exists.mpr ⟨_, evalClosed_spec X H x h⟩) Kc hKL hKR hHO hStrip hMc
  have hadd := privAddedFull_route X H.concrete h Kc hKL hKR hHO dflt _ (List.ofFn z) hyl hMc hseg _ hsegS hhole hStrip
    hKt hSC a₀ hR hwP
  rw [hKR, hfill] at hadd
  have hw₀' : Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) (evalClosedE X H x h) ℓ₀
      (wordCoords (𝐰𝐬𝐩) (𝐗) (turnCoords (𝐗) (𝐜𝐮) (𝐰𝐬𝐩)) (𝐞𝐯))
      (oracleTurns (readerCount_le_textLabelCount _) (decoAlg 𝐏𝐓 𝐃𝐓) 𝐎𝐫 (𝐞𝐯) 0) := by
    have hwcc : wordCoords 𝐖𝐒 (𝐗) (turnCoords (𝐗) (𝐜𝐮) 𝐖𝐒) (𝐄𝐃.run r).1 =
        wordCoords (𝐰𝐬𝐩) (𝐗) (turnCoords (𝐗) (𝐜𝐮) (𝐰𝐬𝐩)) (𝐞𝐯) := by
      rw [hc1]; exact hwc
    have h1 : Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) (evalClosedE X H x h) ℓ₀
        (wordCoords (𝐰𝐬𝐩) (𝐗) (turnCoords (𝐗) (𝐜𝐮) (𝐰𝐬𝐩)) (𝐞𝐯))
        (oracleTurns (readerCount_le_textLabelCount _) (decoAlg 𝐏𝐓 𝐃𝐓) 𝐎𝐫 (𝐄𝐃.run r).1 0) := hwcc ▸ hw₀
    exact (congrArg (fun c => Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X 𝐑 𝐱) (evalClosedE X H x h) ℓ₀
      (wordCoords (𝐰𝐬𝐩) (𝐗) (turnCoords (𝐗) (𝐜𝐮) (𝐰𝐬𝐩)) (𝐞𝐯))
      (oracleTurns (readerCount_le_textLabelCount _) (decoAlg 𝐏𝐓 𝐃𝐓) 𝐎𝐫 c 0)) hc1).mp h1
  have hcomp : 𝐓𝐋𝐔.StrandCompatibleCL (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐈𝐏₀) (𝐎𝐏₀) (𝐗) (𝐰𝐬𝐩) (𝐜𝐮)
      (plusCouponOutLS X 𝐑 𝐱) (fun _ => false) (𝐓𝐂₀) (𝐓𝐅₀) 1 (𝐞𝐯) (List.ofFn z)
      (oracleTurns (readerCount_le_textLabelCount _) (decoAlg 𝐏𝐓 𝐃𝐓) 𝐎𝐫 (𝐞𝐯) 0) [] :=
    privCompatible_route X Cp.tagPeriod hinv hplus hcl (𝐰𝐬𝐩) ⟨[], (List.append_nil _).symm⟩ (𝐜𝐨𝐝𝐞)
    (plusReaders_le X 𝐑 𝐱) (evalClosed_spec X H x h) ℓ₀ (List.ofFn z) _ hc₀ hy₀ hw₀' Ch hO hcar
    (fun l : ℕ => l = plusTrLabel X 𝐑) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) (List.ofFn z) (fun _ _ => rfl) hadd
  have hcomp₀ : 𝐓𝐋𝐔.StrandCompatibleCL (𝐡𝐫) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐈𝐏₀) (𝐎𝐏₀) (𝐗) (𝐰𝐬𝐩) (𝐜𝐮)
      (plusCouponOutLS X 𝐑 𝐱) (fun _ => false) (𝐓𝐂₀) (𝐓𝐅₀) 1 (𝐞𝐯) (List.ofFn z) (𝐎𝐓𝐝) [] := by
    rw [hOr, hc, hP₁, hD₀, hvz, hκ, hc1]; exact hcomp
  -- the decorated program with the input references and the source chains of the transports
  have hLv' : 𝐋𝐯𝐏.run (r, List.ofFn z) = Record.privValues (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (𝐗)
      (coreStripL (𝐤)) (coreLeafL (𝐤)) (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r
      (pubFill dflt (𝐬𝐫𝐜𝐬) (𝐬𝐫𝐜𝐬𝐅) (List.ofFn z)) := by
    have h1 := hLv _ (List.ofFn z) hyl hForced
    rw [hfill] at h1
    exact h1
  have hP0C : ∃ m, eraseDecorated (Record.privP0C (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r) = (𝐰𝐬𝐩) ++ m :=
    eraseDecorated_privP0C (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
      (Record.privVarOf (𝐬𝐫𝐜𝐬)) r hflat
  have hPI : (𝐄𝐃.run r).2 = (Record.privP0C (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r) ++ inSuffix (eraseDecorated (Record.privP0C (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)) (plusTrLabel X 𝐑) (Record.privP0C (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r).length
      (Record.privInLab (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r) (𝐞𝐯) := by
    rw [hrun']
    rfl
  have hsrc : PrivRootSrc X NT H x h pdP dvP cvP memP z (Record.privP0C (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r) := by
    intro u o s t' he
    have h1 := route_srcInputs X H h dflt _ (List.ofFn z) hyl hForced _ hLv' he
    rw [hfill] at h1
    rw [hrun']
    exact h1
  have hI₀ := privRoot_hI₀ X Γ k val hval letterP letter_run NT H x h pdP dvP cvP memP z Dt hc hP₀ hP₁ hD₀ hvz hκ
    (Record.privP0C (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤)) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r) hP0C insP (hvo ▸ hins) hIr hdefD hcomp₀ _ hPI hsrc
  have hin := privRootInputs_recD X Γ k val hval letterP letter_run NT H x h z Dt hc hP₀ hQb hOI hfitD hdefD
    hcomp₀ hI₀
  refine ⟨?hvis, fun ℓ _ => privRoot_hroot X 𝐑 𝐱 _ ℓ, fun ℓ h' => privRoot_hcons X 𝐑 𝐱 _ ℓ h',
    fun ℓ ℓ' y τ => privRoot_huniq X 𝐑 𝐱 (routeRail X) (plusIslandTableI X 𝐁 𝐁𝐊) (plusIslandI_forced X 𝐁 𝐁𝐊)
      (eraseDecorated Dt.P₀) Dt.c hEW ℓ ℓ' y τ, hfitD, hdefD, ?hlive, hin⟩
  case hvis =>
    obtain ⟨m, hm⟩ := rec_hws (X := X) (B := 𝐁) (V := 𝐁𝐊) (cb := recordData) (exprDecoP := 𝐄𝐃) (routeBlocks X).wl
      (𝐫𝐤) (𝐬𝐭) 𝐯𝐨𝐫 r hflat r hrun
    have hOI := Dt.ho
    rw [hIsl, hc] at hOI
    rw [hIsl, hc, hP₀]
    rw [hrun] at hOI ⊢
    rw [hrun] at hm
    exact privRoot_hvis X 𝐁 𝐁𝐊 (𝐫𝐤) r hcov hold hinP _ _ _ ⟨m, hm⟩ hOI
  case hlive =>
    rw [hOr, hc, hP₀, hP₁, hD₀, hvz, hκ, hc1, hwc]
    exact hl0

end Kit

end SymPlGH.Paper.Section14Record
