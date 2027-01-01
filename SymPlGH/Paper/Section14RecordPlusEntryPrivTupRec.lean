module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupStrip
public import SymPlGH.Paper.Section14RecordPlusEntryPrivEvalShapeKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivCoreFactsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootOccs
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryShort

/-!
# The premises of the data of an entry of `D⁺` at a tuple at the evaluation expression of a record (Lemma 14.37)

When the expression read off the input is the evaluation expression of a covered record with old flattened words,
legs in its program and listed readouts of the sides at its detached trees, over a word program extending the program
of the evaluation, and it expands to a closed expansion: its tables outside the island cores are transports, its caps
there are off the rails, the tables of its cores are core tables, its layers are within the arity of the coupons
(`kit_privEvalShapeAt`), its leaf outputs lie on the words of the leaves so that the kept table agrees with the table
at its table nodes (`leafNodesAt_of_shape`, `plusKept_tablesAll`), its occurrences are read at their outputs
(`privOccReadOI`), its island cores reached by the walk have the facts of the cores (`kit_coreFactsL`), its output
words of the tables of the cores are within the bound of the walk (`privTableWord_le`), and its expansion has the
empty input word (`PlusTupKitRec`).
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
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits occKeyLBits slotLBits idColLetterBits TDBase tdBaseBits)
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)
  {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (plusTDatum X (routeTyping X) (kitExtra X B V)).signature u v)
  (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
  (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X (routeTyping X) (kitExtra X B V) Gx,
    ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  {Ctx : Type} (cb : BitEncoding Ctx) (wsOf : Ctx → WordProgram)
  (cOf : Ctx → CExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature)
  (exprDecoP : Program Ctx (CExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature × DecoProgram) cb
    (prodBitEncoding compressBits decoProgramBits))
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
    ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X B V)).letterOf x).val)

set_option quotPrecheck false
set_option hygiene false

/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
/-- The keys of the kit. -/
local notation "𝐱" => kitExtra X B V
/-- The core kinds of the island labels of the route. -/
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel




/-- The lift group. -/
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
/-- The typed datum of the expansion. -/
local notation "𝐑𝐓" => plusTDatum X 𝐑 𝐱
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐱)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐱).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The matrices of the coupons of the datum of the expansion. -/
local notation "𝐦𝐚𝐭" => routeMat (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
/-- The number of labels. -/
local notation "𝐝" => textLabelCount (plusTDatum X 𝐑 𝐱)
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X 𝐑 𝐱)
/-- The datum letters of the expansion are dual to their duals. -/
local notation "𝐡𝐝₀" => (plusCore X 𝐑 𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐗" => datumExpansionAt (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
  (plusIslandTableI X B V)
/-- The chosen tables. -/
local notation "𝐓𝐛" => plusTabsAt X 𝐑 𝐱 Gx val hval
/-- The chosen probe tables. -/
local notation "𝐏𝐭" => plusPtAt X 𝐑 𝐱 Gx val hval
/-- The chosen read tables. -/
local notation "𝐑𝐝" => plusRdAt X 𝐑 𝐱 Gx val hval
/-- The action of the twists on the slot permutations. -/
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
/-- The program of the domain of an entry. -/
local notation "𝐝𝐨𝐦" => plusDomP (𝐓𝐋𝐔) (datumExpansionAt (plusLo X 𝐑 𝐱) 𝐡𝐝₀ (routeRail X) (plusIslandTableI X B V))
      letterP letter_run (𝐫𝐝) (𝐜𝐨𝐝𝐞)
  (fun k ρ => (𝐑𝐓).LiftNatural (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (𝐦𝐚𝐭)
    (plusTwist X 𝐑 𝐱) ρ k) exprDecoP

/-- The table of the route. -/
local notation "𝕋" => routeTable X (routeTyping X)

variable (NT : NodeTables (plusRD X 𝐑 𝐱).signature)

/-- The island data of the kit. -/
local notation "𝐃𝐩" => plusIslandC X B V NT

section Open

attribute [local irreducible] plusCore plusTD

/-- The typed letters. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X 𝐑).names (routePerm X)

/-- The word program of the decorated program of the input. -/
local notation "𝐖𝐒" => eraseDecorated (exprDecoP.run x).2
/-- The typed decorated program of the input. -/
local notation "𝐏𝐓" => typedDecoProgram 𝐓𝐋𝐔 (plusLo X 𝐑 𝐱) 𝐭𝐥 (exprDecoP.run x).2
/-- The reading at the typed datum of the input and the tuple. -/
local notation "𝐃𝐓" => tdReading (marksReading (plusLo X 𝐑 𝐱) slot0 (marksProgram.run (x, ys)) ys vals₀)
  (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) (fun h => (vzP.run (x, ys)).getD h 1)
  (exprDecoP.run x).2 (plusAct X 𝐑 𝐱) (fun i => (kappaP.run (x, ys)).getD i 1)
/-- The turn oracle of the tuple. -/
local notation "𝐎𝐫" => plusTupOr X 𝐑 𝐱 (plusIslandTableI X B V) (routeRail X) cb exprDecoP turnsProgram tvP leafFP x ys
/-- The input oracle of the tuple. -/
local notation "𝐈𝐫" => plusTupIr X 𝐑 𝐱 (plusIslandTableI X B V) (routeRail X) cb exprDecoP insP ivProgram x ys
/-- The word coordinates of the turns. -/
local notation "𝐰𝐩" => turnCoords 𝐗 (letterCupOf (plusLo X 𝐑 𝐱) 𝐡𝐝₀) 𝐖𝐒
/-- The program of the typed letters. -/
local notation "𝐭𝐥𝐏" => routeTypedLetterProgram (routeKeyData X 𝐑).names (routePerm X)
/-- The leaf program of the tables. -/
local notation "𝐥𝐟𝐏" => routeLeafTDP (𝐓𝐛) (plusWL X 𝐑 𝐱) (EvenProg.scalarLedgerOps Γ k)
/-- The carrying coupons of the typed datum. -/
local notation "𝐜𝐫" => plusCarriesT X 𝐑 𝐱 (plusCarries X 𝐑 𝐱) (plusSmT X 𝐑 𝐱)
/-- The leaves of the typed datum. -/
local notation "𝐥𝐟" => plusLeafTD X 𝐑 𝐱 𝐓𝐛
/-- The fallback of the read cups. -/
local notation "𝐜𝐮𝐩𝐅" => plusCupFbP X 𝐑 𝐱 (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X 𝐑 𝐱 (plusCarries X 𝐑 𝐱)
  (plusSmT X 𝐑 𝐱)) (plusTD X 𝐑 𝐱).lo ((plusTD X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (fun _ _ _ => none)
/-- The fallback of the read caps. -/
local notation "𝐜𝐚𝐩𝐅" => plusCapFbP X 𝐑 𝐱 (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X 𝐑 𝐱 (plusCarries X 𝐑 𝐱)
  (plusSmT X 𝐑 𝐱)) (plusTD X 𝐑 𝐱).lo ((plusTD X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (plusTD_capsForced X 𝐑 𝐱)
  (fun _ _ _ => none)
/-- The fallback of the transports. -/
local notation "𝐭𝐫𝐅" => plusTrFbStrandP X 𝐑 𝐱 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusStateTpS X 𝐑 𝐱)
  (plusStateTpS_input X 𝐑 𝐱) (plusStateTpS_output X 𝐑 𝐱) (plusCouponOutS X 𝐑 𝐱) 𝐜𝐫 𝐥𝐟
/-- The weight of the fallbacks. -/
local notation "𝐅𝐖" => plusFbStrandW X 𝐑 𝐱 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusStateTpS X 𝐑 𝐱)
  (plusStateTpS_input X 𝐑 𝐱) (plusStateTpS_output X 𝐑 𝐱) (plusCouponOutS X 𝐑 𝐱) 𝐜𝐫 𝐥𝐟 (plusTD_capsForced X 𝐑 𝐱)
/-- The base program of the walk at the programs of the values, twists, marks, oracle tables and leaf flags. -/
local notation "𝐁𝐏" => plusBaseP 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) 𝐜𝐨𝐝𝐞 (plusTrStrandP X 𝐑) 𝐥𝐟𝐏
  (routeLeafTDLK (𝐓𝐛) (plusWL X 𝐑 𝐱) (EvenProg.scalarLedgerOps Γ k)) 𝐜𝐮𝐩𝐅 𝐜𝐚𝐩𝐅 (plusClStrandP X 𝐑 𝐱) 𝐭𝐫𝐅 𝐅𝐖 Ks
    KB 𝐓𝐋𝐔 𝐡𝐫 𝐗 letterP letter_run 𝐭𝐥 𝐭𝐥𝐏 (fun y l => routeTypedLetterProgram_run (routeKeyData X 𝐑).names (routePerm X)
      (routeDatumAt X 𝐑) y l) (plusAct X 𝐑 𝐱) slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP


/-- The decorated program of the input. -/
local notation "𝐏𝟎" => (exprDecoP.run x).2
/-- The reading of the marks of the variables at the tuple. -/
local notation "𝐃𝟎" => marksReading (plusLo X 𝐑 𝐱) slot0 (marksProgram.run (x, ys)) ys vals₀
/-- The values of the decorations. -/
local notation "𝐯𝐳" => fun h => (vzP.run (x, ys)).getD h 1
/-- The twists of the decorations. -/
local notation "𝛋" => fun i => (kappaP.run (x, ys)).getD i 1
/-- The environment of the walk at the base. -/
local notation "𝐞𝐧𝐯" => ((((exprDecoP.run x).1.tokens, EvenProg.recsOf (textLabelCode (plusRD X 𝐑 𝐱))
  (eraseDecorated 𝐏𝟎) [] (exprDecoP.run x).1 0 0), ys), ((EvenProg.liftRecsOf 𝐓𝐋𝐔 𝐗 (eraseDecorated 𝐏𝟎)
    𝐜𝐨𝐝𝐞 (plusAct X 𝐑 𝐱) ys (exprDecoP.run x).1 0, wordPermTable 𝐓𝐋𝐔 𝐗 (eraseDecorated 𝐏𝟎)),
      (𝐁𝐏).run (x, ys)))
set_option maxRecDepth 8000
/-- The facts of the environment of the walk at the base. -/
local notation "𝐄𝐅" => plusEnvFacts 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱) 𝐇 𝐝 𝐓𝐋𝐔
  (routeUntyped X 𝐑) 𝐗 letterP letter_run 𝐜𝐨𝐝𝐞 (textLabelCode (plusRD X 𝐑 𝐱)) (plusAct X 𝐑 𝐱) 𝐭𝐥
  (plusTD X 𝐑 𝐱).lo 𝐃𝟎 (plusUntyped_readerCountT X 𝐑 𝐱) 𝐯𝐳 𝛋 (plusWord_hmate X 𝐑 𝐱) (plusWord_hdual X 𝐑 𝐱)
  (plusWord_hlo X 𝐑 𝐱) (plusUntyped_loT X 𝐑 𝐱) 𝐏𝟎 (exprDecoP.run x).1 ys ((𝐁𝐏).run (x, ys))
  (EvenProg.envLP_run ..) Ks
  (plusBaseCtx_plusBaseP 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) 𝐜𝐨𝐝𝐞 (plusTrStrandP X 𝐑) 𝐥𝐟𝐏
    (routeLeafTDLK (𝐓𝐛) (plusWL X 𝐑 𝐱) (EvenProg.scalarLedgerOps Γ k)) 𝐜𝐮𝐩𝐅 𝐜𝐚𝐩𝐅 (plusClStrandP X 𝐑 𝐱) 𝐭𝐫𝐅 𝐅𝐖 Ks KB
    𝐓𝐋𝐔 𝐡𝐫 𝐗 letterP letter_run 𝐭𝐥 𝐭𝐥𝐏 (fun y l => routeTypedLetterProgram_run (routeKeyData X 𝐑).names (routePerm X)
      (routeDatumAt X 𝐑) y l) (plusAct X 𝐑 𝐱) slot0 loProgram cb exprDecoP vzP kappaP marksProgram
    turnsProgram insP tvP ivProgram leafFP hlo (plusUntyped_readerCountT X 𝐑 𝐱) (plusWord_hlo X 𝐑 𝐱) (plusUntyped_loT X 𝐑 𝐱)
    (plusWord_hdual X 𝐑 𝐱) (plusWord_hmate X 𝐑 𝐱) hKs vals₀ x ys)
/-- The condition of the walk at the nodes of the island cores. -/
local notation "𝐐𝐨" => privQo 𝐃𝐩 𝐫𝐝 (plusAct X 𝐑 𝐱) 𝐏𝐓 𝐃𝐓 𝐡𝐝₀ 𝐖𝐒 (plusTrLabel X 𝐑) (readerCount_le_textLabelCount 𝐑𝐓)
  𝐜𝐨𝐝𝐞 (plusTwist X 𝐑 𝐱) (plusTD X 𝐑 𝐱).lo 𝐭𝐥 (plusReaders_le X 𝐑 𝐱) 𝐰𝐩 (routeUntyped X 𝐑) 𝐎𝐫 𝐈𝐫


/-- The oracle table of the base holds the turn oracle of the tuple at every offset. -/
local notation "𝐡𝐭𝐮𝐫𝐧𝐬" => otAt_plusBaseP_routeOracle X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) 𝐓𝐛
  (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) 𝐇 𝐜𝐨𝐝𝐞 (plusTrStrandP X 𝐑) 𝐥𝐟𝐏
  (routeLeafTDLK (𝐓𝐛) (plusWL X 𝐑 𝐱) (EvenProg.scalarLedgerOps Γ k)) 𝐜𝐮𝐩𝐅 𝐜𝐚𝐩𝐅 (plusClStrandP X 𝐑 𝐱) 𝐭𝐫𝐅 𝐅𝐖 Ks KB
  𝐓𝐋𝐔 𝐡𝐫 letterP letter_run 𝐭𝐥 𝐭𝐥𝐏 (fun y l => routeTypedLetterProgram_run (routeKeyData X 𝐑).names
    (routePerm X) (routeDatumAt X 𝐑) y l) (plusAct X 𝐑 𝐱) slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP tvP
  ivProgram leafFP (coreStripL 𝐤) (fun l h => (coreLeaf_disj _ l ((hleafC l).symm.trans h)).2) (plusWord_hmate X 𝐑 𝐱)
  (fun l u v e he => by
    rw [(hleafC l).trans (congrFun (leafOfCore_eq_coreLeafL 𝐤) l).symm]
    exact plusIslandTableI_lifts X B V l u v e he) (x, ys) hE₀ hlet hone

/-- The catalogue of the kit. -/
local notation "𝐂𝐚𝐭" => plusCatalogue X B V
/-- The evaluation data of the kit. -/
local notation "𝐄𝐯" => kitEvalData X B V
/-- The evaluation expression of the record. -/
local notation "𝐜𝐄" => (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2
/-- The shape of the evaluation expression of the record over the word program of the input. -/
local notation "𝐒𝐇" => kit_privEvalShapeAt X B V K NT r hcov hold hinP hdec sel starts
  (eraseDecorated (exprDecoP.run x).2) hws

/-- The bound of the ports of the island data is within the bound of the words of the walk. -/
local notation "𝐡𝐊𝐋𝐖" => hKT.trans (tdWalkCapsRK 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱) 𝐇 𝐝 KT
  𝐞𝐧𝐯   (𝐄𝐅).2.1 (plusTupOr X 𝐑 𝐱 (plusIslandTableI X B V) (routeRail X) cb exprDecoP turnsProgram tvP leafFP x ys)
  (fun off => ⟨off, 𝐡𝐭𝐮𝐫𝐧𝐬 off⟩)).2.2.2.2.2.2.2.2

set_option maxHeartbeats 4000000 in
/-- **The premises of the data of an entry of `D⁺` at a tuple at the evaluation expression of a covered record**:
`PlusTupKitStrip` when the expression read off the input is the evaluation expression of a covered record with old
flattened words, legs in its program and listed readouts of the sides at its detached trees, over a word program
extending the program of the evaluation, with a closed expansion: the facts of its shape (`kit_privEvalShapeAt`), the
kept table agreeing with the table at its table nodes (`plusKept_tablesAll` at `leafNodesAt_of_shape`), its
occurrences read at their outputs (`privOccReadOI`, the closures of its island cores at closure labels by
`kitDetached_closeL`), the output words of the tables of the cores bounded (`privTableWord_le`) by the bound of the
ports of the island data, at most `KT`, within the bound of the words of the walk (`tdWalkCapsRK`), and the empty input
word of its expansion. -/
def PlusTupKitRec (K : RecordKit) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (sel starts : ℕ → ℕ → ℕ → Bool)
    (s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) (KT Cw ew : ℕ) (Ks KB : ℕ) (hKs : 1 ≤ Ks)
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a)) (loProgram : _) (hlo : _) (vzP : _)
    (kappaP : _) (marksProgram : _) (turnsProgram : _) (insP : _) (tvP : _) (ivProgram : _) (leafFP : Program ℕ Bool NB BB)
    (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l)
    (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (hexpP0 : _) (x : Ctx) (ys : List (Fin 𝐝))
    (hc : (exprDecoP.run x).1 = 𝐜𝐄)
    (hws : ∃ m, eraseDecorated (exprDecoP.run x).2 = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE₀ : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (⟨[], [], E₀⟩, ps₀))
    (hy : _) (hHO : _) (LH : _) (SH : _) (PH : _) (HPA : _)
    (hN : _) (hCap : _) (hTL : _) (hSR : _) (hKT : 𝐃𝐩.K ≤ KT) (hlet : _) (hone : _)
    (hislP : _) (hCw : _) (hew : _) (hstripOT : _) (hkfOT : _) :=
  PlusTupKitStrip X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run NT s₀ KT Cw ew Ks KB hKs slot0 loProgram
    hlo vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP hleafC vals₀ hexpP0 x ys hy hHO LH SH PH HPA
    (by rw [hc]; exact kit_coreFactsL X B V K NT r hcov hold hinP sel starts _ hws)
    (plusKept_tablesAll X B V 𝐃𝐩 rfl rfl (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1
      ((leafNodesAt_iff_tablesAll _ _ _ _).mp (leafNodesAt_of_shape (isIslandC (coreCloseL 𝐤)) coreLeafL_trLabel
        𝐃𝐩.leaf_disj _ (by rw [hc]; exact (𝐒𝐇).1) (by rw [hc]; exact (𝐒𝐇).2.2.1))))
    hN hCap hTL hSR (by rw [hc]; exact (𝐒𝐇).1) (by rw [hc]; exact (𝐒𝐇).2.2.1) (by rw [hc]; exact (𝐒𝐇).2.1)
    (fun hE => by rw [hE₀] at hE; cases hE; rfl)
    (privTableWord_le (D := 𝐃𝐩) _ (by rw [hc]; exact (𝐒𝐇).1) (by rw [hc]; exact (𝐒𝐇).2.2.1) 𝐡𝐊𝐋𝐖) 𝐡𝐊𝐋𝐖
    (E := ⟨[], [], E₀⟩) (ps := ps₀) hE₀ hlet hone hislP hCw hew
    (hc ▸ privOccReadOI (plusCatalogue X B V) (kitEvalData X B V) K r hcov sel starts (coreCloseL 𝐤)
      (fun t w sg hm hsg => kitDetached_closeL X B V NT K r hcov t w sg hm hsg))
    (by rw [hc]; exact (𝐒𝐇).2.2.2.1) hstripOT hkfOT

end Open

end SymPlGH.Paper.Section14Record
