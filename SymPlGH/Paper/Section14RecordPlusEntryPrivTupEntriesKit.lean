module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupEntriesRecord
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoExprPrinted
public import SymPlGH.Paper.Section14RecordPlusEvalKitPrograms
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoVarOf
public import SymPlGH.Paper.Section14RecordPlusDatumWords
public import SymPlGH.Paper.Section14RecordPlusPorts
public import SymPlGH.Paper.Section14RecordPlusDecoProgramMain
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingRootFacts
public import SymPlGH.Paper.Section14RecordPlusDatumProgramsMain
public import SymPlGH.Paper.Section14RecordPlusDatumProgramsKit
public import SymPlGH.Paper.Section14RecordOutcomeFacts

/-!
# The premises of the data of an entry of `D⁺` at a tuple at the kit and at the closed outcome (Lemma 14.43)

At the kit, with the programs of the catalogue, of the evaluation data and of the record kit, every part of the
printer of the evaluation expression with its decorated program and the input references is printed at a record of
the run with a face and a covered content of the plane, so the premises of the data of an entry of `D⁺` at a tuple hold
there with no printer premise left (`plusTupKitEntries_kit`). At the closed record at the end of the run at the record
kit of the route the facts of the root hold (`specSome_outcome`, `evalRoot_outcome`, `below_nodup_outcome`), and so do
the premises (`plusTupKitEntries_outcome`).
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
  {Ctx : Type} (cb : BitEncoding Ctx)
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
    (𝐃𝐩.keyK (routeRail X)) 𝐓𝐋𝐔 𝐡𝐫 𝐗 letterP letter_run 𝐭𝐥 𝐭𝐥𝐏 (fun y l =>
      routeTypedLetterProgram_run (routeKeyData X 𝐑).names (routePerm X) (routeDatumAt X 𝐑) y l) (plusAct X 𝐑 𝐱) slot0 loProgram cb
    exprDecoP vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP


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
    (routeLeafTDLK (𝐓𝐛) (plusWL X 𝐑 𝐱) (EvenProg.scalarLedgerOps Γ k)) 𝐜𝐮𝐩𝐅 𝐜𝐚𝐩𝐅 (plusClStrandP X 𝐑 𝐱) 𝐭𝐫𝐅 𝐅𝐖 Ks
    (𝐃𝐩.keyK (routeRail X))
    𝐓𝐋𝐔 𝐡𝐫 𝐗 letterP letter_run 𝐭𝐥 𝐭𝐥𝐏 (fun y l => routeTypedLetterProgram_run (routeKeyData X 𝐑).names (routePerm X)
      (routeDatumAt X 𝐑) y l) (plusAct X 𝐑 𝐱) slot0 loProgram cb exprDecoP vzP kappaP marksProgram
    turnsProgram insP tvP ivProgram leafFP hlo (plusUntyped_readerCountT X 𝐑 𝐱) (plusWord_hlo X 𝐑 𝐱) (plusUntyped_loT X 𝐑 𝐱)
    (plusWord_hdual X 𝐑 𝐱) (plusWord_hmate X 𝐑 𝐱) hKs vals₀ x ys)
/-- The condition of the walk at the nodes of the island cores. -/
local notation "𝐐𝐨" => privQo 𝐃𝐩 𝐫𝐝 (plusAct X 𝐑 𝐱) 𝐏𝐓 𝐃𝐓 𝐡𝐝₀ 𝐖𝐒 (plusTrLabel X 𝐑) (readerCount_le_textLabelCount 𝐑𝐓)
  𝐜𝐨𝐝𝐞 (plusTwist X 𝐑 𝐱) (plusTD X 𝐑 𝐱).lo 𝐭𝐥 (plusReaders_le X 𝐑 𝐱) 𝐰𝐩 (routeUntyped X 𝐑) 𝐎𝐫 𝐈𝐫

/-- Retyping gives the typed words of the untyped selected words. -/
local notation "𝐡𝐫𝐭𝐋" => letters_den_retypeRef (T := 𝐓𝐋𝐔) (lo := plusLo X 𝐑 𝐱) (tl := 𝐭𝐥)
  (loT := (plusTD X 𝐑 𝐱).lo) (P := (exprDecoP.run x).2)
  (D₀ := marksReading (plusLo X 𝐑 𝐱) slot0 (marksProgram.run (x, ys)) ys vals₀) (untyped := routeUntyped X 𝐑)
  (hcount := plusUntyped_readerCountT X 𝐑 𝐱) (vals := fun h => (vzP.run (x, ys)).getD h 1)
  (κ := fun i => (kappaP.run (x, ys)).getD i 1) (hun := fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm)
  (hunlo := plusUntyped_loT X 𝐑 𝐱) (hlo := plusWord_hlo X 𝐑 𝐱) (hdual := plusWord_hdual X 𝐑 𝐱)
  (hmate := plusWord_hmate X 𝐑 𝐱)
/-- The bound of the ports of the island-core entries. -/
local notation "𝐊𝐈" => max 𝐃𝐩.K ((𝐃𝐩.locals ++ 𝐃𝐩.leafEntries).foldr (fun y m => max m (max y.2.1.length
  y.2.2.length)) 0)
/-- The oracle table of the base holds the turn oracle of the tuple at every offset. -/
local notation "𝐡𝐭𝐮𝐫𝐧𝐬" => otAt_plusBaseP_routeOracle X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) 𝐓𝐛
  (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) 𝐇 𝐜𝐨𝐝𝐞 (plusTrStrandP X 𝐑) 𝐥𝐟𝐏
  (routeLeafTDLK (𝐓𝐛) (plusWL X 𝐑 𝐱) (EvenProg.scalarLedgerOps Γ k)) 𝐜𝐮𝐩𝐅 𝐜𝐚𝐩𝐅 (plusClStrandP X 𝐑 𝐱) 𝐭𝐫𝐅 𝐅𝐖 Ks
  (𝐃𝐩.keyK (routeRail X)) 𝐓𝐋𝐔 𝐡𝐫 letterP letter_run 𝐭𝐥 𝐭𝐥𝐏 (fun y l => routeTypedLetterProgram_run (routeKeyData X 𝐑).names
    (routePerm X) (routeDatumAt X 𝐑) y l) (plusAct X 𝐑 𝐱) slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP tvP
  ivProgram leafFP (coreStripL 𝐤) (fun l h => (coreLeaf_disj _ l ((hleafC l).symm.trans h)).2) (plusWord_hmate X 𝐑 𝐱)
  (fun l u v e he => by
    rw [(hleafC l).trans (congrFun (leafOfCore_eq_coreLeafL 𝐤) l).symm]
    exact plusIslandTableI_lifts X B V l u v e he) (x, ys) hE hlet hone

/-- The catalogue of the kit. -/
local notation "𝐂𝐚𝐭" => plusCatalogue X B V
/-- The evaluation data of the kit. -/
local notation "𝐄𝐯" => kitEvalData X B V
/-- The evaluation expression of the record. -/
local notation "𝐜𝐄" => (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2

/-- The values of the base of leaves. -/
local notation "𝐕𝐕" => (𝐑𝐓).Perms ⋊[actHom (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul] 𝐇
/-- The starts of the runs of the record. -/
local notation "𝐒𝐭" => Record.runStarts 𝐂𝐚𝐭 K r
/-- The strips of the route. -/
local notation "𝐬𝐥" => coreStripL 𝐤
/-- The leaves of the route. -/
local notation "𝐝𝐥" => coreLeafL 𝐤
/-- The label of the transports. -/
local notation "𝐭𝐫" => plusTrLabel X 𝐑
/-- The decorated prefix of the walk of the record. -/
local notation "𝐏𝐝" => privDecoPrefix (Record.privPlusDeco 𝐂𝐚𝐭 wl K varOf r) (Record.privIsl 𝐂𝐚𝐭 𝐄𝐯 K r)
/-- The pairs of the input and a tuple. -/
local notation "𝐂𝐘" => prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))
/-- The input of a pair of the input and a tuple. -/
local notation "𝐢𝐧" => (projectFirst cb (listBitEncoding (finBitEncoding 𝐝)))
/-- The tokens of the printed expression at a tuple. -/
local notation "𝐭𝐨𝐤𝐏" => (edToksP (R₀ := plusRD X 𝐑 𝐱) exprDecoP).comp 𝐢𝐧
/-- The printed decorated program at a tuple. -/
local notation "𝐩𝐝𝐏" => ((projectSecond _ _).comp exprDecoP).comp 𝐢𝐧
/-- The word program of the printed decorated program at a tuple. -/
local notation "𝐰𝐬𝐏" => (edWsP (R₀ := plusRD X 𝐑 𝐱) exprDecoP).comp 𝐢𝐧
/-- The length of the printed decorated program at a tuple. -/
local notation "𝐌𝐏" => (edLenP (R₀ := plusRD X 𝐑 𝐱) exprDecoP).comp 𝐢𝐧
/-- The printed list of values at a tuple. -/
local notation "𝐋𝐯𝐏" => valListP 𝐩𝐝𝐏 pdP dvP cvP memP
/-- The oracle table of the record as a program. -/
local notation "𝐭𝐮𝐫𝐧𝐬𝐏" => privTurnsP (R₀ := plusRD X 𝐑 𝐱) wsP BaseP (CutGraph.routeRailP X) 𝐭𝐫
  (routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) (plusLeafFP X) cbP 𝐃𝐩.K 𝐭𝐨𝐤𝐏
/-- The input table of the record as a program. -/
local notation "𝐢𝐧𝐬𝐏" => inputsInsP edP 𝐭𝐫 (d := 𝐝)

/-- The programs of the evaluation data at the kit. -/
local notation "𝐄𝐏" => kitEvalPrograms X B V CP
/-- The strings of the listed readouts at the kit. -/
local notation "𝐝𝐙" => kitDecZP X B V CP
/-- The labels of the listed readouts at the kit. -/
local notation "𝐝𝐋" => kitDecLP X B
/-- The closure labels at the kit. -/
local notation "𝐜𝐥𝐏" => kitCloseLabelP X B V
/-- The strip test of the route. -/
local notation "𝐬𝐥𝐏" => routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel
/-- The leaf test of the route. -/
local notation "𝐝𝐥𝐏" => plusLeafFP X

set_option maxHeartbeats 4000000 in
/-- **The premises of the data of an entry of `D⁺` at a tuple at the kit** (Lemma 14.43): `plusTupKitEntries_printed`
with every part of the printer printed by the programs of the catalogue, of the evaluation data and of the record kit
(`privEvalCP`, `privEvalWsP`, `privIslWP`, `privPlusDecoP`, `privExLabP`, `privCoresKP`, `privCopyLabKP`,
`privStripsKP`, `privIn0KP`, `privInYKP`, `privBaseKP`, `privCopyBaseKP`), at a record of the run with a face and a
covered content of the plane whose listed readouts are listed at the kit, the private variables read by `vP`. -/
def plusTupKitEntries_kit (CP : (plusCatalogue X B V).Programs) (K : RecordKit) (KP : K.PlusPrograms)
    (lofP : Program Letter ℕ PB NB) (hlof : ∀ a, lofP.run a = ((plusDataKit X B V).X.letterOf a).val)
    (flLetterP : Program Letter Word PB (listBitEncoding PB)) (hfl : ∀ a, flLetterP.run a = flatLetter B.wl a)
    (vP : Program (ℕ × Record) ℕ (prodBitEncoding NB recordData) NB) (r : Record)
    (hinv : RunInv K r) (hf : r.faces ≠ []) (hroot : r.rootNode < r.exprs.length) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (hsome : ∀ i, Record.specNode r i = true →
      ((𝐂𝐚𝐭.nodePlus r.program (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) 𝐒𝐭) K (r.exprLegs K)
          (fun _ => none) i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode 𝐂𝐚𝐭 𝐄𝐯 K (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) 𝐒𝐭) r (r.exprLegs K) (fun _ => none) i
          (r.exprs.getD i (.cup 0))).isSome))
    (hsP : ((evalFrom 𝐂𝐚𝐭 𝐄𝐯 K (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) 𝐒𝐭) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE : CExpr.expandVars 𝐗 (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K 𝐒𝐭 r).2 =
      some (⟨[], [], E₀⟩, ps₀))
    (s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) (Ks : ℕ) (hKs : 1 ≤ Ks)
    (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hGx : ∀ i, ∃ j, Gx j = plusGateFam X 𝐑 𝐱 i)
    (pdP : Program (Record × List (Fin 𝐝)) ℕ (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝))) NB)
    (dvP : Program (Record × List (Fin 𝐝)) (List 𝐕𝐕) (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (valB 𝐕𝐕)))
    (cvP : Program (ℕ × (Record × List (Fin 𝐝))) 𝐕𝐕
      (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))) (valB 𝐕𝐕))
    (memP : Program (Record × List (Fin 𝐝)) (List 𝐕𝐕) (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (valB 𝐕𝐕)))
    (z : Fin ps₀.length → Fin 𝐝) (hd : _) :=
  have hwt : r.WellTyped K := hinv.typed
  have hl : (𝐂𝐚𝐭).WordsListed r.program := plusCatalogue_wordsListed X B V r.program
  have hold : (𝐂𝐚𝐭).OldWords r.program := kit_oldWords X B V r.program
  have hflat : (𝐂𝐚𝐭).flat r.program = flatD B.wl r.program := rfl
  have hinP := Record.exprLegs_inProgram K r hwt
  have hZ := kit_decZReads X B V CP K r
  have hR : ∀ i t w, r.exprs.getD i (.cup 0) = .detached t w →
      IslandReads (Cat := 𝐂𝐚𝐭) (Ev := 𝐄𝐯) (K := K) 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 r.program t w := by
    intro i t w he
    have hi : r.exprs[i]? = some (.detached t w) := by
      rcases Nat.lt_or_ge i r.exprs.length with h | h
      · rw [List.getD_eq_getElem _ _ h] at he
        rw [List.getElem?_eq_getElem h, he]
      · rw [List.getD_eq_default _ _ h] at he
        cases he
    refine kit_islandReads X B V CP K hK r.program t w (hcov _ (List.mem_of_getElem? hi)) ?_
    intro m hm
    exact hdec i t w _ hi (by unfold evalDetached; rw [hm])
  have hsl : ∀ l, 𝐬𝐥𝐏.run l = 𝐬𝐥 l := routeStripLP_run (routeTable X 𝐑) (routeTable X 𝐑).islandLabel
  have hdl : ∀ l, 𝐝𝐥𝐏.run l = 𝐝𝐥 l := plusLeafFP_run X
  have hwin : LeafWindows (Cat := 𝐂𝐚𝐭) (Ev := 𝐄𝐯) (K := K) 𝐬𝐥 𝐝𝐥 𝐃𝐩.K r :=
    kit_hleafWin X B V NT K r hcov hold hinP hdec (Record.fwdOut 𝐂𝐚𝐭 K r) 𝐒𝐭 _ ⟨[], (List.append_nil _).symm⟩
  have hv : ∀ v, vP.run (v, r) = (fun v => vP.run (v, r)) v := fun _ => rfl
  plusTupKitEntries_printed X B V Gx Γ k val hval letterP letter_run NT B.wl K (fun v => vP.run (v, r)) r hcov hwt
    hinP hdec hflat hK hinv.backward hsome hsP (privPrinted_hsQ r hinv hl hold hcov hroot)
    (below_rootNode_nodup r hinv hf) hE s₀ Ks hKs Cp finite hGx
    (privEvalCP CP 𝐄𝐏 KP 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 lofP) (privExLabP CP 𝐄𝐏 KP 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 lofP flLetterP vP)
    (privIn0KP CP 𝐄𝐏 KP 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 lofP flLetterP vP) (privInYKP CP 𝐄𝐏 KP 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 lofP flLetterP vP 𝐬𝐥𝐏 𝐝𝐥𝐏 𝐃𝐩.K)
    (privPlusDecoP CP KP lofP flLetterP vP) (privIslWP CP 𝐄𝐏 KP 𝐝𝐙) (privEvalWsP CP 𝐄𝐏 KP 𝐝𝐙 flLetterP)
    (privCoresKP CP 𝐄𝐏 KP 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 lofP flLetterP 𝐬𝐥𝐏 𝐝𝐥𝐏 𝐃𝐩.K)
    (privCopyLabKP CP 𝐄𝐏 KP 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 lofP flLetterP vP 𝐬𝐥𝐏 𝐝𝐥𝐏) (privStripsKP CP 𝐄𝐏 KP 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 lofP 𝐬𝐥𝐏)
    (privEvalCP_run CP 𝐄𝐏 KP 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 lofP hlof r hinv hf hsP hZ hR)
    (privPlusDecoP_run CP KP lofP flLetterP vP B.wl hlof hfl r hinv hf hl hold hcov hroot hflat _ hv)
    (privIslWP_run CP 𝐄𝐏 KP 𝐝𝐙 r hZ) (privEvalWsP_run CP 𝐄𝐏 KP 𝐝𝐙 flLetterP B.wl hfl r hflat hZ)
    (fun e _ => privExLabP_run CP 𝐄𝐏 KP 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 lofP flLetterP vP B.wl hlof hfl r hinv hf hl hold hcov hroot hflat
      hsP hZ hR _ hv e)
    (privCoresKP_run CP 𝐄𝐏 KP 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 lofP flLetterP 𝐬𝐥𝐏 𝐝𝐥𝐏 𝐃𝐩.K B.wl hlof hfl r hinv hf hflat hsP hZ hR 𝐬𝐥 𝐝𝐥
      hsl hdl hwin)
    (fun cw _ k' _ => privCopyLabKP_run CP 𝐄𝐏 KP 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 lofP flLetterP vP 𝐬𝐥𝐏 𝐝𝐥𝐏 B.wl hlof hfl r hinv hf hl hold
      hcov hroot hflat hsP hZ hR _ hv 𝐬𝐥 𝐝𝐥 hsl hdl cw.1 k')
    (privStripsKP_run CP 𝐄𝐏 KP 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 lofP flLetterP 𝐬𝐥𝐏 B.wl hlof hfl r hinv hf hl hold hcov hroot hflat hsP hZ
      hR 𝐬𝐥 hsl)
    (fun e _ => privIn0KP_run CP 𝐄𝐏 KP 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 lofP flLetterP vP B.wl hlof hfl r hinv hf hl hold hcov hroot hflat
      hsP hZ hR _ hv e)
    (fun e _ a b h => privInYKP_run CP 𝐄𝐏 KP 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 lofP flLetterP vP 𝐬𝐥𝐏 𝐝𝐥𝐏 𝐃𝐩.K B.wl hlof hfl r hinv hf hl
      hold hcov hroot hflat hsP hZ hR _ hv 𝐬𝐥 𝐝𝐥 hsl hdl hwin e a b h)
    (privBaseKP CP 𝐄𝐏 KP 𝐝𝐙 lofP flLetterP vP)
    (privCopyBaseKP CP 𝐄𝐏 KP 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 lofP flLetterP vP 𝐬𝐥𝐏 𝐝𝐥𝐏 𝐃𝐩.K) pdP dvP cvP memP z
    (privBaseKP_run CP 𝐄𝐏 KP 𝐝𝐙 lofP flLetterP vP B.wl hlof hfl r hinv hf hl hold hcov hroot hflat hZ _ hv
      (List.ofFn z))
    (fun off => privCopyBaseKP_run CP 𝐄𝐏 KP 𝐝𝐙 𝐝𝐋 𝐜𝐥𝐏 lofP flLetterP vP 𝐬𝐥𝐏 𝐝𝐥𝐏 𝐃𝐩.K B.wl hlof hfl r hinv hf hl
      hold hcov hroot hflat hsP hZ hR _ hv 𝐬𝐥 𝐝𝐥 hsl hdl hwin (List.ofFn z) off) hd

end Open

section Outcome

variable {mG' : ℕ}
  (Gxr : Fin mG' → Σ u v, OExpr (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature u v)
  (Γr : Type) [CommGroup Γr] [Fintype (CommGroup.torsion Γr)] (kr : ℕ)
  (valr : ScalarLedger Γr kr →* (routeLetters X).K.Kˣ)
  (hvalr : ∀ c ∈ plusEntryF X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) Gxr,
    ∃ g, ((valr g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  (letterPr : Program (ℕ × Bool) ℕ PB NB)
  (letter_runr : ∀ x, letterPr.run x = ((datumExpansionAt (plusLo X (routeTyping X)
    (kitExtra X (routeBlocks X) (routeBanks X)))
    ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
      (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
        (plusIslandTableI X (routeBlocks X) (routeBanks X))).letterOf x).val)
  (NTr : NodeTables (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature)

set_option maxHeartbeats 4000000 in
/-- **The premises of the data of an entry of `D⁺` at a tuple at the closed record at the end of the run**
(Lemma 14.43): `plusTupKitEntries_kit` at the record kit of the route with the programs of the datum
(`concreteCataloguePrograms`, `datumKitPrograms`, `datumLetterOfP`, `datumWlP`), the facts of the root holding at the
closed record (`outcome_facts`, `specSome_outcome`, `evalRoot_outcome`), the detached boxes starting at the bank wire
read forwards (`recordKit_detached_src_false`). -/
def plusTupKitEntries_outcome (r' : ℕ) {r : Record} {root : ℕ}
    (h : RunInv (recordKit X r') r) (hp : PlusInv (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r)
    (hcl : r.IsClosed root) (vP : Program (ℕ × Record) ℕ (prodBitEncoding NB recordData) NB)
    (hdec : _) {E₀ : _} {ps₀ : List ℕ} (hE : _) (s₀ : _) (Ks : ℕ) (hKs : 1 ≤ Ks)
    (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType) (hGx : _) (pdP : _) (dvP : _) (cvP : _)
    (memP : _) (z : Fin ps₀.length → Fin _) (hd : _) :=
  have hof := outcome_facts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') h hp hcl
  have hf : r.faces ≠ [] := by rw [hcl.2.2.2]; exact List.cons_ne_nil _ _
  plusTupKitEntries_kit X (routeBlocks X) (routeBanks X) Gxr Γr kr valr hvalr letterPr letter_runr NTr
    (concreteCataloguePrograms X) (recordKit X r') (datumKitPrograms X r') (datumLetterOfP X) (datumLetterOfP_run X)
    (datumWlP X) (datumWlP_run X) vP r h hf hof.2.2.1 hof.2.1 hdec (recordKit_detached_src_false X r')
    (specSome_outcome X r' h hp hcl) (evalRoot_outcome X r' h hp hcl) (E₀ := E₀) (ps₀ := ps₀) hE s₀ Ks hKs Cp
    finite hGx pdP dvP cvP memP z hd

end Outcome

end SymPlGH.Paper.Section14Record
