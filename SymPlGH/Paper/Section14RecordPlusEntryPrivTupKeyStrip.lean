module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupStrip
public import SymPlGH.Paper.Section14RecordPlusEntryBaseWindows
public import SymPlGH.Paper.Section14RecordPlusEntryBaseOraclesAt
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSStripOut
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSIsland
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootKeepsKit
public import SymPlGH.Paper.Section14RecordPlusEntryCouponOutputs
public import SymPlGH.Paper.Section14RecordPlusEntryEvalLift

/-!
# The outputs of the island-core table nodes of the walk of an entry of `D⁺` at a tuple (Lemma 14.37)

At the kit, under the walk of the private expression and at the bound of the windows of the base given by the key bound
of the island data: along the outputs of the island cores, the program of the strips computes the output of the typed
image of every strip entry kept on its oracle value (`kit_hstripOT`), and the program of the other island-core entries
computes the output of the typed image of every listed entry (`kit_hkfOT`). Both are stated in the form of the
corresponding premises of `PlusTupKitStrip`.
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
    (𝐃𝐩.keyK (routeRail X)) 𝐓𝐋𝐔 𝐡𝐫 𝐗 letterP letter_run 𝐭𝐥 𝐭𝐥𝐏 (fun y l => routeTypedLetterProgram_run (routeKeyData X 𝐑).names (routePerm X)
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
    (routeLeafTDLK (𝐓𝐛) (plusWL X 𝐑 𝐱) (EvenProg.scalarLedgerOps Γ k)) 𝐜𝐮𝐩𝐅 𝐜𝐚𝐩𝐅 (plusClStrandP X 𝐑 𝐱) 𝐭𝐫𝐅 𝐅𝐖 Ks (𝐃𝐩.keyK (routeRail X))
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
/-- The relifting algebra of the typed decorated program. -/
local notation "𝐀𝐑𝐓" => liftSelReliftTD (plusLo X 𝐑 𝐱) 𝐭𝐥 (plusTD X 𝐑 𝐱).lo (plusSlotTwist X 𝐑 𝐱) 𝐏𝟎 𝐃𝟎
  (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) 𝐯𝐳 𝛋 (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm)
  (plusUntyped_loT X 𝐑 𝐱) (plusWord_hlo X 𝐑 𝐱) (plusWord_hdual X 𝐑 𝐱) (plusWord_hmate X 𝐑 𝐱) (plusActsOnSorts X 𝐑 𝐱)
/-- The references of the typed decorated program are consistent. -/
local notation "𝐇𝐂" => refCons_typed 𝐓𝐋𝐔 (routeUntyped X 𝐑) (plusLo X 𝐑 𝐱) 𝐭𝐥 𝐏𝟎 𝐃𝐓 (plusWord_hmate X 𝐑 𝐱)
  (plusWord_hdual X 𝐑 𝐱) (plusWord_hlo X 𝐑 𝐱) (plusUntyped_loT X 𝐑 𝐱)
/-- Retyping keeps the untyped selected words at the typed program. -/
local notation "𝐑𝐓𝐃" => untypeSel_den_retypeRef (plusLo X 𝐑 𝐱) 𝐭𝐥 (plusTD X 𝐑 𝐱).lo (plusSlotTwist X 𝐑 𝐱) 𝐏𝟎 𝐃𝟎
  (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) 𝐯𝐳 𝛋 (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm)
  (plusUntyped_loT X 𝐑 𝐱) (plusWord_hlo X 𝐑 𝐱) (plusWord_hdual X 𝐑 𝐱)
/-- The condition of the walk along the outputs of the island cores. -/
local notation "𝐂𝐂'" => TDWalkC' 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 (routeUntyped X 𝐑) (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm)
  (plusAct X 𝐑 𝐱) 𝐏𝐓 𝐃𝐓 (plusUntyped_loT X 𝐑 𝐱) (plusActsOnSorts X 𝐑 𝐱) 𝐇𝐂 (plusLo X 𝐑 𝐱) 𝐏𝟎 𝐑𝐓𝐃 𝐗 𝐖𝐒
  (EvenProg.outPC 𝐓𝐋𝐔 𝐗 𝐖𝐒) 𝐐𝐨
/-- The retyping of a selection of the walk at a lift. -/
local notation "𝐫𝐭" => rtR 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 (routeUntyped X 𝐑) (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm)
  (plusAct X 𝐑 𝐱) 𝐏𝐓 𝐃𝐓 (plusUntyped_loT X 𝐑 𝐱) (plusActsOnSorts X 𝐑 𝐱) 𝐇𝐂 (plusLo X 𝐑 𝐱) 𝐏𝟎

/-- The bound of the windows and keys of the island data. -/
local notation "𝐊𝐰" => 𝐃𝐩.keyK (routeRail X)
/-- The bound of the oracle values of the listed island-core entries. -/
local notation "𝐊𝐓" => (𝐃𝐩.locals ++ 𝐃𝐩.leafEntries).foldr (fun y m => max m (((plusIslandTableI X B V y.1 y.2.1
  y.2.2).map fun e => (readSlots e).length).getD 0)) 0

set_option linter.unusedSectionVars false in
include wsOf cOf in
set_option maxHeartbeats 1000000 in
/-- **The program of the island-core entries other than the strips outputs the output of the typed image of the
entry** (the premise `hkfOT` of `PlusTupKitStrip` at the key bound of the island data): along the outputs of the
island cores, at every table node off the strips the program `plusKfOP` on the retyped input computes `kfOutT` at the
oracle value of the node (`tupleOpen_hkfOT`; the entry is listed with short ports and oracle value by
`RouteIslandC.kfEntry_of_routeQt`, on the facts of the environment at the base, its windows `plusBaseP_wins` and its
oracle table `otAt_plusBaseP_routeOracle`). -/
theorem kit_hkfOT (_s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) (_KT : ℕ) (Ks : ℕ) (hKs : 1 ≤ Ks)
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (loProgram : Program Letter (Fin (plusRD X 𝐑 𝐱).letters) EvenProg.letterBits (finBitEncoding (plusRD X 𝐑 𝐱).letters))
    (hlo : ∀ a, loProgram.run a = 𝐗.letterOf a)
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l)
    (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (x : Ctx) (ys : List (Fin 𝐝))
    {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (E, ps))
    (hlet : WordNodesFit 𝐓𝐋𝐔 𝐗 (eraseDecorated (exprDecoP.run x).2) (fun _ J off =>
      NodeLetterFit 𝐗 (eraseDecorated (exprDecoP.run x).2) 𝐰𝐩 (turnsProgram.run (x, ys)) (exprDecoP.run x).2 J off) 1
        (exprDecoP.run x).1 0)
    (hone : WordNodesFit 𝐓𝐋𝐔 𝐗 (eraseDecorated (exprDecoP.run x).2) (fun _ J off => ∀ l s t,
      J = .table l s t → coreStripL 𝐤 l = false →
        RefsOneLetter (exprDecoP.run x).2 (((turnsProgram.run (x, ys)).lookup off).getD (.lit []))) 1
        (exprDecoP.run x).1 0) :
    ∀ l a b q v, EvenProg.SubAt (exprDecoP.run x).1 0 0 (.table l a b) q v → ∀ off (ρ : 𝐇) (t : 𝐇)
      (τ : (𝐀𝐑𝐓).Sel), (𝐂𝐂') (.table l a b) (EvenProg.yseg ys v (CExpr.table (S := (plusRD X 𝐑 𝐱).signature) l a b))
      off ρ τ → coreStripL 𝐤 l = false →
      (plusKfOP X B V Gx Γ k val hval NT).run (𝐞𝐧𝐯, (5, EvenProg.rootAt q (CExpr.table (S := (plusRD X 𝐑 𝐱).signature)
        l a b), v, off, (ρ, 1, t), encTyped 𝐓𝐋𝐔 (routeUntyped X 𝐑) (𝐞𝐧𝐯).2.1.2 (𝐫𝐭 ρ τ).1)) =
      encTyped 𝐓𝐋𝐔 (routeUntyped X 𝐑) (𝐞𝐧𝐯).2.1.2 (kfOutT (plusTD_laws X 𝐑 𝐱) 𝐓𝐋𝐔 (plusTypedImage X 𝐑 𝐱)
        (plusLo X 𝐑 𝐱) (plusIslandTableI X B V) 𝐏𝐓 𝐃𝐓 (plusCouponOutS X 𝐑 𝐱) l (portWordAt 𝐖𝐒 a) (portWordAt 𝐖𝐒 b) ρ
        (selTurns (readerCount_le_textLabelCount 𝐑𝐓) (DecoSel.den 𝐏𝐓 𝐃𝐓 (𝐎𝐫 off))) (𝐫𝐭 ρ τ).1) := by
  have h := tupleOpen_hkfOT (R₀ := plusRD X 𝐑 𝐱) (H := 𝐇) (d := 𝐝) (T := 𝐓𝐋𝐔) (readers := 𝐫𝐝) (hreaders := 𝐡𝐫)
    (un := routeUntyped X 𝐑) (hun := fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (act := plusAct X 𝐑 𝐱)
    (xl := plusLo X 𝐑 𝐱) (tl := 𝐭𝐥) (loT := (plusTD X 𝐑 𝐱).lo) (hτ := plusSlotTwist X 𝐑 𝐱)
    (hcount := plusUntyped_readerCountT X 𝐑 𝐱) (hunlo := plusUntyped_loT X 𝐑 𝐱) (hlo := plusWord_hlo X 𝐑 𝐱)
    (hdual := plusWord_hdual X 𝐑 𝐱) (hmate := plusWord_hmate X 𝐑 𝐱) (hS := plusActsOnSorts X 𝐑 𝐱)
    (lo₀ := plusLo X 𝐑 𝐱) (hd₀ := 𝐡𝐝₀) (rail := routeRail X) (table₀ := plusIslandTableI X B V) (ys := ys)
    (P₀ := 𝐏𝟎) (P₁ := 𝐏𝟎) (D₀ := 𝐃𝟎) (vz := 𝐯𝐳) (κ := 𝛋) (Qo := 𝐐𝐨) (c := (exprDecoP.run x).1)
    (Tb := 𝐓𝐛) (LB := EvenProg.scalarLedgerOps Γ k) (Gl := plusGl X 𝐑) (e := 𝐞𝐧𝐯)
    (Im := plusTypedImage X 𝐑 𝐱) (couponOut := plusCouponOutS X 𝐑 𝐱) (hr := readerCount_le_textLabelCount 𝐑𝐓)
    (stripL := coreStripL 𝐤) (Or := 𝐎𝐫) (hact1 := plusAct_one X 𝐑 𝐱) (hrtL := 𝐡𝐫𝐭𝐋)
    (DT₀ := plusConstReading X B V) (hDT := rfl) (hlo' := plusWord_hlo X 𝐑 𝐱) (hmate' := plusWord_hmate X 𝐑 𝐱)
    (hdual' := plusWord_hdual X 𝐑 𝐱) (KFE := 𝐃𝐩.locals ++ 𝐃𝐩.leafEntries) (Kw := 𝐊𝐰) (KT' := 𝐊𝐓) (KI := 𝐊𝐰)
    (hKI := le_refl _) (hc := rfl)
    (hwins := plusBaseP_wins 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) 𝐜𝐨𝐝𝐞 (plusTrStrandP X 𝐑) 𝐥𝐟𝐏
      (routeLeafTDLK (𝐓𝐛) (plusWL X 𝐑 𝐱) (EvenProg.scalarLedgerOps Γ k)) 𝐜𝐮𝐩𝐅 𝐜𝐚𝐩𝐅 (plusClStrandP X 𝐑 𝐱) 𝐭𝐫𝐅 𝐅𝐖 Ks
      𝐊𝐰 𝐓𝐋𝐔 𝐡𝐫 𝐗 letterP letter_run 𝐭𝐥 𝐭𝐥𝐏 (fun y l => routeTypedLetterProgram_run
        (routeKeyData X 𝐑).names (routePerm X) (routeDatumAt X 𝐑) y l) (plusAct X 𝐑 𝐱) slot0 loProgram cb exprDecoP vzP
      kappaP marksProgram turnsProgram insP tvP ivProgram leafFP (x, ys))
    (hwords := word_eraseDecorated_typed (plusWord_hmate X 𝐑 𝐱) (plusWord_hdual X 𝐑 𝐱) 𝐏𝟎)
    (hctx := (𝐄𝐅).2.1) (hfits := (𝐄𝐅).2.2.1) (hsl := (𝐄𝐅).2.2.2.2.1) (hks := (𝐄𝐅).2.2.2.2.2) (hturns := 𝐡𝐭𝐮𝐫𝐧𝐬)
    (hOr := fun off => noDupRef_routeOracleExt _ _ _ _ _ _ _ _ _ _ _ _ _ off) (hdw := 𝐃𝐩.datumWords)
    (hQ := fun _ _ _ _ _ _ hq hl' => 𝐃𝐩.kfEntry_of_routeQt hq.1.1 hq.2.1 hl' (routeRail X)
      (fun y hy => length_coreLeafEntries _ _ y hy))
  exact h

/-- The bound of the ports of the strip entries. -/
local notation "𝐊𝐒" => max 𝐃𝐩.K ((𝐃𝐩.locals ++ 𝐃𝐩.leafEntries).foldr (fun y m => max m (max y.2.1.length
  y.2.2.length)) 0)

set_option linter.unusedSectionVars false in
include wsOf cOf in
set_option maxHeartbeats 1000000 in
/-- **The program of the strips outputs the output of the typed image of every strip entry kept on its oracle value**
(the premise `hstripOT` of `PlusTupKitStrip` at the key bound of the island data): along the outputs of the island
cores, at every strip table node the program `plusStripOP` on the retyped input computes `kfOutST` at the oracle value
of the node (`tupleOpen_hstripOT`, `RouteIslandC.privQo_stripOP` under the gate law of the strips
`plusIslandC_gateMid`, the untwisted entries of the island table, the facts of the environment at the base and its
oracle table `otAt_plusBaseP_routeOracle`). -/
theorem kit_hstripOT (_s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) (_KT : ℕ) (Ks : ℕ) (hKs : 1 ≤ Ks)
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (loProgram : Program Letter (Fin (plusRD X 𝐑 𝐱).letters) EvenProg.letterBits (finBitEncoding (plusRD X 𝐑 𝐱).letters))
    (hlo : ∀ a, loProgram.run a = 𝐗.letterOf a)
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (hleafC : ∀ l, leafFP.run l = coreLeafL 𝐤 l)
    (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (x : Ctx) (ys : List (Fin 𝐝))
    {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (E, ps))
    (hlet : WordNodesFit 𝐓𝐋𝐔 𝐗 (eraseDecorated (exprDecoP.run x).2) (fun _ J off =>
      NodeLetterFit 𝐗 (eraseDecorated (exprDecoP.run x).2) 𝐰𝐩 (turnsProgram.run (x, ys)) (exprDecoP.run x).2 J off) 1
        (exprDecoP.run x).1 0)
    (hone : WordNodesFit 𝐓𝐋𝐔 𝐗 (eraseDecorated (exprDecoP.run x).2) (fun _ J off => ∀ l s t,
      J = .table l s t → coreStripL 𝐤 l = false →
        RefsOneLetter (exprDecoP.run x).2 (((turnsProgram.run (x, ys)).lookup off).getD (.lit []))) 1
        (exprDecoP.run x).1 0) :
    ∀ l a b q v, EvenProg.SubAt (exprDecoP.run x).1 0 0 (.table l a b) q v → ∀ off (ρ : 𝐇) (t : 𝐇)
      (τ : (𝐀𝐑𝐓).Sel), (𝐂𝐂') (.table l a b) (EvenProg.yseg ys v (CExpr.table (S := (plusRD X 𝐑 𝐱).signature) l a b))
      off ρ τ → coreStripL 𝐤 l = true →
      (plusStripOP X B V Gx Γ k val hval NT).run (𝐞𝐧𝐯, (5, EvenProg.rootAt q (CExpr.table
        (S := (plusRD X 𝐑 𝐱).signature) l a b), v, off, (ρ, 1, t), encTyped 𝐓𝐋𝐔 (routeUntyped X 𝐑) (𝐞𝐧𝐯).2.1.2
        (𝐫𝐭 ρ τ).1)) =
      encTyped 𝐓𝐋𝐔 (routeUntyped X 𝐑) (𝐞𝐧𝐯).2.1.2 (kfOutST (plusTD_laws X 𝐑 𝐱) 𝐓𝐋𝐔 𝐏𝐓 𝐃𝐓 (plusTypedImage X 𝐑 𝐱)
        (plusLo X 𝐑 𝐱) (plusIslandTableI X B V) (plusCouponOutS X 𝐑 𝐱) l (portWordAt 𝐖𝐒 a) (portWordAt 𝐖𝐒 b) ρ
        (selTurns (readerCount_le_textLabelCount 𝐑𝐓) (DecoSel.den 𝐏𝐓 𝐃𝐓 (𝐎𝐫 off))) (𝐎𝐫 off) (𝐫𝐭 ρ τ).1) := by
  have hSt := RouteIslandC.privQo_stripOP (Tb := 𝐓𝐛) (LB := EvenProg.scalarLedgerOps Γ k) (Gl := plusGl X 𝐑)
    (D := 𝐃𝐩) (I := plusTypedImage X 𝐑 𝐱) (couponOut := plusCouponOutS X 𝐑 𝐱)
    (couponLetters := plusCouponOutS_letters X 𝐑 𝐱) (readers := 𝐫𝐝) (hreaders := 𝐡𝐫) (un := routeUntyped X 𝐑)
    (hun := fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (hunlo := plusUntyped_loT X 𝐑 𝐱) (KI := 𝐊𝐒)
    (act := plusAct X 𝐑 𝐱) (hd₀ := 𝐡𝐝₀) (ws := 𝐖𝐒) (trLabel := plusTrLabel X 𝐑) (d := 𝐝)
    (hr := readerCount_le_textLabelCount 𝐑𝐓) (code := 𝐜𝐨𝐝𝐞) (A := plusTwist X 𝐑 𝐱) (lo' := (plusTD X 𝐑 𝐱).lo)
    (tl := 𝐭𝐥) (hrL := plusReaders_le X 𝐑 𝐱) (wp := 𝐰𝐩) (hgm := plusIslandC_gateMid X B V NT)
    (hKI := le_max_left _ _) (PT := 𝐏𝐓) (DT := 𝐃𝐓) (Or := 𝐎𝐫) (Ir := 𝐈𝐫) (en := 𝐞𝐧𝐯)
    (hctx := (𝐄𝐅).2.1) (hfits := (𝐄𝐅).2.2.1) (hsl := (𝐄𝐅).2.2.2.2.1) (hks := (𝐄𝐅).2.2.2.2.2) (htab := (𝐄𝐅).1)
    (hturns := 𝐡𝐭𝐮𝐫𝐧𝐬) (hA1 := plusTwist_unit X 𝐑 𝐱) (hact := plusAct_one X 𝐑 𝐱) (hwp := fun _ _ => rfl)
    (hU := fun l u v e' _ he => plusIslandI_untwistedAll X B V l u v e' he)
  have h := tupleOpen_hstripOT (R₀ := plusRD X 𝐑 𝐱) (H := 𝐇) (d := 𝐝) (T := 𝐓𝐋𝐔) (readers := 𝐫𝐝) (hreaders := 𝐡𝐫)
    (un := routeUntyped X 𝐑) (hun := fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (act := plusAct X 𝐑 𝐱)
    (xl := plusLo X 𝐑 𝐱) (tl := 𝐭𝐥) (loT := (plusTD X 𝐑 𝐱).lo) (hτ := plusSlotTwist X 𝐑 𝐱)
    (hcount := plusUntyped_readerCountT X 𝐑 𝐱) (hunlo := plusUntyped_loT X 𝐑 𝐱) (hlo := plusWord_hlo X 𝐑 𝐱)
    (hdual := plusWord_hdual X 𝐑 𝐱) (hmate := plusWord_hmate X 𝐑 𝐱) (hS := plusActsOnSorts X 𝐑 𝐱)
    (lo₀ := plusLo X 𝐑 𝐱) (hd₀ := 𝐡𝐝₀) (rail := routeRail X) (table₀ := plusIslandTableI X B V) (ys := ys)
    (P₀ := 𝐏𝟎) (P₁ := 𝐏𝟎) (D₀ := 𝐃𝟎) (vz := 𝐯𝐳) (κ := 𝛋) (Qo := 𝐐𝐨) (c := (exprDecoP.run x).1)
    (Tb := 𝐓𝐛) (LB := EvenProg.scalarLedgerOps Γ k) (Gl := plusGl X 𝐑) (e := 𝐞𝐧𝐯)
    (Im := plusTypedImage X 𝐑 𝐱) (couponOut := plusCouponOutS X 𝐑 𝐱) (hr := readerCount_le_textLabelCount 𝐑𝐓)
    (stripL := coreStripL 𝐤) (Or := 𝐎𝐫) (hact1 := plusAct_one X 𝐑 𝐱) (hrtL := 𝐡𝐫𝐭𝐋)
    (stripOP := plusStripOP X B V Gx Γ k val hval NT)
    (hQt := fun _ _ _ _ _ _ hq _ => (routeQt_table 𝐓𝐋𝐔 𝐫𝐝 (plusAct X 𝐑 𝐱) 𝐏𝐓 𝐃𝐓 (plusLo X 𝐑 𝐱) 𝐡𝐝₀ (routeRail X)
      (plusIslandTableI X B V) 𝐖𝐒 (plusTrLabel X 𝐑) (readerCount_le_textLabelCount 𝐑𝐓) 𝐜𝐨𝐝𝐞 (plusTwist X 𝐑 𝐱)
      (plusTD X 𝐑 𝐱).lo 𝐭𝐥 (plusReaders_le X 𝐑 𝐱) 𝐰𝐩 𝐎𝐫 𝐈𝐫 hq.1.1).imp fun _ h => by exact h.1)
    (hSt := hSt)
  exact h

end Open

end SymPlGH.Paper.Section14Record
