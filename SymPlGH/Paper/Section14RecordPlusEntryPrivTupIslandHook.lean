module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupRec
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslPIslands
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupKeyStrip
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslPNamesKit
public import SymPlGH.Even.Direct.Route.RouteLocLabelsP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsBank

/-!
# The hook of the island cores of the walk of an entry of `D⁺` at a tuple at the kit (Lemma 14.43)

At the kit, at the evaluation expression of a covered record with old flattened words read off the input, over a word
program extending the program of the evaluation and at the bound of the windows of the base given by the key bound of
the island data, the program of the hook of the island cores at the coupon matrix of the islands (`plusIslPI`)
computes, at every composite of the expression passing the island test, the hook of the island cores at the lifts
(`routeIHL`) with the keyed handles of the local maps (`plusLH`), of the word subdivisions (`plusSH`) and of the leaves
(`plusPH`) of the island data at that matrix and the turn oracle of the tuple (`kit_hislP`).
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

/-- The expansion of the route at the kept table of the island data. -/
local notation "𝐗𝐑" => (plusCore X 𝐑 𝐱).routeExpansion 𝐟 𝐜 (routeRail X) 𝐃𝐩.keptTable
/-- The untyped letter of a typed slot. -/
local notation "𝐔𝐋" => untypeLetter (R := plusTDatum X 𝐑 𝐱) (R₀ := plusRD X 𝐑 𝐱) 𝐫𝐝 (routeUntyped X 𝐑)
  (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm)
/-- The coupon matrix of the islands. -/
local notation "𝐦𝐏" => plusMatP X 𝐑 𝐱
/-- The gate labels of the strips at the coupon matrix of the islands. -/
local notation "𝐠𝐥" => fun a Q => plusGateLabelsAt X 𝐑 𝐱 (plusMatP X 𝐑 𝐱) a Q
/-- The weight of the ledger. -/
local notation "𝐰𝐭" => (EvenProg.scalarLedgerOps Γ k).wt
/-- The consistent labellings at the lifts. -/
local notation "𝐂𝐨𝐧𝐬" => (𝐓𝐋𝐔).consTL (plusTD_laws X 𝐑 𝐱) 𝐦𝐏 (plusTwist X 𝐑 𝐱) (plusAct X 𝐑 𝐱) 𝐫𝐝
/-- The local matrices at the lifts. -/
local notation "𝐥𝐦𝐚𝐭" => (𝐓𝐋𝐔).lmatTL (plusTD_laws X 𝐑 𝐱) 𝐦𝐏 (plusTwist X 𝐑 𝐱) 𝐫𝐝 𝐡𝐫 (plusMLs X 𝐑 𝐱)
/-- The probe rows at the lifts. -/
local notation "𝐩𝐫𝐨𝐰" => (𝐓𝐋𝐔).prowTL (plusTD_laws X 𝐑 𝐱) 𝐦𝐏 (plusTwist X 𝐑 𝐱) 𝐫𝐝 𝐡𝐫 (plusMLs X 𝐑 𝐱)
/-- The keyed handle of the gates of the strips. -/
local notation "𝐆𝐀𝐓𝐄" => gateHL (laws := plusTD_laws X 𝐑 𝐱) (R₀ := plusRD X 𝐑 𝐱) 𝐓𝐋𝐔 𝐦𝐏 (plusTwist X 𝐑 𝐱) 𝐫𝐝 𝐡𝐫
  (plusMLs X 𝐑 𝐱) 𝐏𝐭 𝐃𝐩.far 𝐃𝐩.dualL 𝐃𝐩.nextPort 𝐃𝐩.gate 𝐠𝐥 𝐊𝐰 𝐰𝐭
/-- The keyed handle of the identities of the strips. -/
local notation "𝐈𝐃𝐋" => idLHL (laws := plusTD_laws X 𝐑 𝐱) (R₀ := plusRD X 𝐑 𝐱) 𝐓𝐋𝐔 𝐦𝐏 (plusTwist X 𝐑 𝐱) 𝐫𝐝 𝐡𝐫
  (plusMLs X 𝐑 𝐱) 𝐏𝐭 𝐊𝐰 𝐰𝐭
/-- The probe handle of the identities of the strips. -/
local notation "𝐈𝐃𝐏" => idProbeHL (laws := plusTD_laws X 𝐑 𝐱) (R₀ := plusRD X 𝐑 𝐱) 𝐓𝐋𝐔 𝐦𝐏 (plusTwist X 𝐑 𝐱) 𝐫𝐝 𝐡𝐫
  (plusMLs X 𝐑 𝐱) 𝐏𝐭 𝐰𝐭
/-- The permutation of the input words of the subterms. -/
local notation "𝐈𝐏" => EvenProg.inPC 𝐓𝐋𝐔 𝐗 𝐖𝐒
/-- The permutation of the output words of the subterms. -/
local notation "𝐎𝐏" => EvenProg.outPC 𝐓𝐋𝐔 𝐗 𝐖𝐒

/-- **The keyed handle of the local maps of the island cores of the walk of an entry of `D⁺` at the kit**: `localHKL` at the coupon matrix of the islands, at the word program and the typed reading of the input and
the tuple, over the expansion at the kept table of the island data, at the turn oracle of the tuple. -/
def plusLH (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (x : Ctx) (ys : List (Fin 𝐝)) :
    CExpr (plusRD X 𝐑 𝐱).signature → List (Fin 𝐝) → ℕ → 𝐇 → 𝐑𝐓.Perms → 𝐇 → 𝐏𝐭.LEntry :=
  localHKL 𝐜𝐨𝐝𝐞 (readerCount_le_textLabelCount 𝐑𝐓) (plusReaders_le X 𝐑 𝐱) 𝐖𝐒 (𝐃𝐩.routeWP (routeRail X) 𝐏𝟎)
    (decoAlg 𝐏𝐓 𝐃𝐓) 𝐏𝐭 𝐗𝐑 𝐎𝐫 𝐰𝐭 𝐂𝐨𝐧𝐬 (𝐓𝐋𝐔).σ (fun w l => (𝐓𝐋𝐔).word w l) 𝐥𝐦𝐚𝐭

/-- **The keyed handle of the word subdivisions of the island cores of the walk of an entry of `D⁺` at the kit**: `stripSHKL` at the coupon matrix of the islands, at the word program and the typed
reading of the input and the tuple, with the far letters, duals, next ports, gates and identity handles of the island
data, at its key bound. -/
def plusSH (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (x : Ctx) (ys : List (Fin 𝐝)) :=
  stripSHKL 𝐜𝐨𝐝𝐞 (plusAct X 𝐑 𝐱) 𝐈𝐏 𝐎𝐏 𝐖𝐒 𝐗𝐑 𝐀𝐑𝐓 𝐏𝐭 𝐏𝐓 𝐃𝐓 𝐎𝐫 (𝐓𝐋𝐔).σ 𝐃𝐩.far 𝐃𝐩.dualL
    (nextCapL 𝐃𝐩.nextPort 𝐊𝐰) (fun y => routeUntyped X 𝐑 ((plusTD X 𝐑 𝐱).lo y)) 𝐔𝐋 𝐔𝐋
    (refLift 𝐓𝐋𝐔 (routeUntyped X 𝐑) 𝐏𝐓 𝐃𝐓) 𝐆𝐀𝐓𝐄 𝐈𝐃𝐏 𝐈𝐃𝐋 𝐊𝐰

/-- **The keyed handle of the leaves of the island cores of the walk of an entry of `D⁺` at the kit**: `leafHKL` at the coupon matrix of the islands, at the word program and the typed reading of the input and
the tuple, over the expansion at the kept table of the island data, at the turn oracle of the tuple and the turn bound
of the island data. -/
def plusPH (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vzP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (kappaP : Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)))
    (marksProgram : Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (turnsProgram : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (tvP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (x : Ctx) (ys : List (Fin 𝐝)) :=
  leafHKL 𝐜𝐨𝐝𝐞 (readerCount_le_textLabelCount 𝐑𝐓) (plusReaders_le X 𝐑 𝐱) 𝐖𝐒 (𝐃𝐩.routeWP (routeRail X) 𝐏𝟎)
    (decoAlg 𝐏𝐓 𝐃𝐓) 𝐏𝐭 𝐗𝐑 𝐎𝐫 𝐰𝐭 𝐂𝐨𝐧𝐬 𝐀𝐑𝐓 𝐩𝐫𝐨𝐰 (𝐃𝐩.turnKR (routeRail X))

/-- The catalogue of the kit. -/
local notation "𝐂𝐚𝐭" => plusCatalogue X B V
/-- The evaluation data of the kit. -/
local notation "𝐄𝐯" => kitEvalData X B V
/-- The evaluation expression of the record. -/
local notation "𝐜𝐄" => (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2
/-- The shape of the evaluation expression of the record over the word program of the input. -/
local notation "𝐒𝐇" => kit_privEvalShapeAt X B V K NT r hcov hold hinP hdec sel starts
  (eraseDecorated (exprDecoP.run x).2) hws
/-- The base of the walk holds the typed decorated program of the input. -/
local notation "𝐁𝐎𝐊" => (⟨(𝐄𝐅).2.1, (𝐄𝐅).2.2.1, (𝐄𝐅).2.2.2.2.1, (𝐄𝐅).2.2.2.2.2⟩ : EvenProg.BaseOK 𝐓𝐛 (plusGl X 𝐑) 𝐏𝐓 𝐃𝐓
  (SymPlGH.Record.Direct.CompileProg.lensOf 𝐏𝐓) (typedDecoVals 𝐯𝐳 𝐏𝟎 (plusAct X 𝐑 𝐱) 𝛋) Ks (𝐁𝐏.run (x, ys)))

set_option linter.unusedSectionVars false in
include wsOf cOf in
set_option maxHeartbeats 2000000 in
/-- **The program of the hook of the island cores computes the hook of the island cores at the lifts** (the premise
`hislP` of `PlusTupKitStrip` at the key bound of the island data; Lemma 14.43): at the evaluation expression of a covered record with old flattened words, legs in its program and listed
readouts of the sides at its detached trees, over a word program extending the program of the evaluation, at every
composite of the expression passing the island test, the program `plusIslPI` computes the hook `routeIHL` with the keyed
handles `plusLH`, `plusSH`, `plusPH`, for every output handle of the walk (`routeIslPLK_walk` at the coupon matrix of
the islands; the environment and the base by `plusEnvFacts`, the lengths of the base by `lens_typedAddr_of_baseOK`, the
kept table agreeing with the table by `plusKept_tablesAll`, the windows of the base by `plusBaseP_wins`, the oracle
table of the base by `otAt_plusBaseP_routeOracle`, the named nodes, leaf ties and probe forms of the island cores by
`kit_evalWithG_islandForms`). -/
theorem kit_hislP (K : RecordKit) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (sel starts : ℕ → ℕ → ℕ → Bool) (Ks : ℕ) (hKs : 1 ≤ Ks)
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
    (hc : (exprDecoP.run x).1 = 𝐜𝐄)
    (hws : ∃ m, eraseDecorated (exprDecoP.run x).2 = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m)
    {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (E, ps))
    (hlet : WordNodesFit 𝐓𝐋𝐔 𝐗 (eraseDecorated (exprDecoP.run x).2) (fun _ J off =>
      NodeLetterFit 𝐗 (eraseDecorated (exprDecoP.run x).2) 𝐰𝐩 (turnsProgram.run (x, ys)) (exprDecoP.run x).2 J off) 1
        (exprDecoP.run x).1 0)
    (hone : WordNodesFit 𝐓𝐋𝐔 𝐗 (eraseDecorated (exprDecoP.run x).2) (fun _ J off => ∀ l s t,
      J = .table l s t → coreStripL 𝐤 l = false →
        RefsOneLetter (exprDecoP.run x).2 (((turnsProgram.run (x, ys)).lookup off).getD (.lit []))) 1
        (exprDecoP.run x).1 0)
    (HOUT : CExpr (plusRD X 𝐑 𝐱).signature → List (Fin 𝐝) → ℕ → 𝐇 → (𝐀𝐑𝐓).Sel → (𝐀𝐑𝐓).Sel) :
    ∀ f g q v, EvenProg.SubAt (exprDecoP.run x).1 0 0 (.comp f g) q v → isIslandC (coreCloseL 𝐤) (.comp f g) = true →
      ∀ off (ρ : 𝐇) (τ : (𝐀𝐑𝐓).Sel),
      (plusIslPI X B V Gx Γ k val hval NT).run (𝐞𝐧𝐯, ((10, EvenProg.rootAt q (.comp f g), v, off, (ρ, 1, 1),
          encTyped 𝐓𝐋𝐔 (routeUntyped X 𝐑) (𝐞𝐧𝐯).2.1.2 τ.1),
        encTyped 𝐓𝐋𝐔 (routeUntyped X 𝐑) (𝐞𝐧𝐯).2.1.2 (outOL 𝐜𝐨𝐝𝐞 (plusAct X 𝐑 𝐱) 𝐈𝐏 𝐎𝐏 𝐖𝐒 𝐀𝐑𝐓 HOUT (.comp f g)
          (EvenProg.yseg ys v (.comp f g)) off ρ τ).1)) =
      fun col => routeIHL 𝐓𝐛 𝐓𝐋𝐔 𝐫𝐝 𝐡𝐫 (plusAct X 𝐑 𝐱) 𝐜𝐨𝐝𝐞 𝐈𝐏 𝐎𝐏 𝐖𝐒 𝐀𝐑𝐓 𝐏𝐭 𝐑𝐝 (coreCloseL 𝐤) (coreLocalL 𝐤)
        (coreStripL 𝐤) (plusLH X B V Gx Γ k val hval cb exprDecoP NT slot0 vzP kappaP marksProgram turnsProgram
          tvP leafFP vals₀ x ys)
        (plusSH X B V Gx Γ k val hval cb exprDecoP NT slot0 vzP kappaP marksProgram turnsProgram tvP leafFP
          vals₀ x ys)
        (plusPH X B V Gx Γ k val hval cb exprDecoP NT slot0 vzP kappaP marksProgram turnsProgram tvP leafFP
          vals₀ x ys)
        (.comp f g) (EvenProg.yseg ys v (.comp f g)) off ρ τ
        (outOL 𝐜𝐨𝐝𝐞 (plusAct X 𝐑 𝐱) 𝐈𝐏 𝐎𝐏 𝐖𝐒 𝐀𝐑𝐓 HOUT (.comp f g) (EvenProg.yseg ys v (.comp f g)) off ρ τ) col := by
  have hF := kit_evalWithG_islandForms X B V K r hcov hold sel starts (eraseDecorated (exprDecoP.run x).2) hws
  rw [← hc] at hF
  obtain ⟨hnLoc, hnLeaf, hties, hnStrip, hpf⟩ := hF
  have hkept := plusKept_tablesAll X B V 𝐃𝐩 rfl rfl (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1
    ((leafNodesAt_iff_tablesAll _ _ _ _).mp (leafNodesAt_of_shape (isIslandC (coreCloseL 𝐤)) coreLeafL_trLabel
      𝐃𝐩.leaf_disj _ (by rw [hc]; exact (𝐒𝐇).1) (by rw [hc]; exact (𝐒𝐇).2.2.1)))
  exact routeIslPLK_walk (D := 𝐃𝐩) (railT := routeRail X) (Tb := 𝐓𝐛) (LB := EvenProg.scalarLedgerOps Γ k)
    (Gl := plusGl X 𝐑) (d := 𝐝) (readers := 𝐫𝐝) (hreaders := 𝐡𝐫) (un := routeUntyped X 𝐑)
    (hun := fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) (act := plusAct X 𝐑 𝐱) (Pt := 𝐏𝐭) (Rd := 𝐑𝐝)
    (code₀ := textLabelCode (plusRD X 𝐑 𝐱)) (locLP := routeLocLP (𝕋) (𝕋).islandLabel)
    (stripLP := routeStripLP (𝕋) (𝕋).islandLabel) (hr := readerCount_le_textLabelCount (𝐑𝐓))
    (code := 𝐜𝐨𝐝𝐞) (hrL := plusReaders_le X 𝐑 𝐱) (wt := 𝐰𝐭) (Cons := 𝐂𝐨𝐧𝐬) (lift := (𝐓𝐋𝐔).σ)
    (ty := fun w l => (𝐓𝐋𝐔).word w l) (lmatL := 𝐥𝐦𝐚𝐭) (prowL := 𝐩𝐫𝐨𝐰)
    (eS := EvenProg.slotLBits (plusRD X 𝐑 𝐱).letters (𝐫𝐝)) (sF := 𝐔𝐋) (sD := 𝐔𝐋) (mat := 𝐦𝐏) (A := plusTwist X 𝐑 𝐱)
    (ML := plusMLs X 𝐑 𝐱) (gl := 𝐠𝐥) (loT := (plusTD X 𝐑 𝐱).lo) (hτ := plusSlotTwist X 𝐑 𝐱) (P₁ := 𝐏𝟎) (D₀ := 𝐃𝟎)
    (hcount := plusUntyped_readerCountT X 𝐑 𝐱) (vz := 𝐯𝐳) (κ := 𝛋) (hunlo := plusUntyped_loT X 𝐑 𝐱)
    (hlo := plusWord_hlo X 𝐑 𝐱) (hS := plusActsOnSorts X 𝐑 𝐱) (mate := tablePerm_dual D DL DR C X.fixed X.finite)
    letterP letter_run (exprDecoP.run x).1 𝐏𝟎 ys (𝐁𝐏.run (x, ys)) 𝐞𝐧𝐯 (EvenProg.envLP_run ..) (𝐄𝐅).1 𝐁𝐎𝐊 (𝐄𝐅).2.1 (𝐄𝐅).2.2.1 (plusAct_one X 𝐑 𝐱)
    (fun w => lens_typedAddr_of_baseOK (plusWord_hmate X 𝐑 𝐱) (plusWord_hdual X 𝐑 𝐱) 𝐁𝐎𝐊 w 1) ⟨E, ps, hE⟩ hkept
    (plusBaseP_wins 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) 𝐜𝐨𝐝𝐞 (plusTrStrandP X 𝐑) 𝐥𝐟𝐏
      (routeLeafTDLK (𝐓𝐛) (plusWL X 𝐑 𝐱) (EvenProg.scalarLedgerOps Γ k)) 𝐜𝐮𝐩𝐅 𝐜𝐚𝐩𝐅 (plusClStrandP X 𝐑 𝐱) 𝐭𝐫𝐅 𝐅𝐖 Ks
      𝐊𝐰 𝐓𝐋𝐔 𝐡𝐫 𝐗 letterP letter_run 𝐭𝐥 𝐭𝐥𝐏 (fun y l => routeTypedLetterProgram_run
        (routeKeyData X 𝐑).names (routePerm X) (routeDatumAt X 𝐑) y l) (plusAct X 𝐑 𝐱) slot0 loProgram cb exprDecoP vzP
      kappaP marksProgram turnsProgram insP tvP ivProgram leafFP (x, ys))
    (word_eraseDecorated_typed (plusWord_hmate X 𝐑 𝐱) (plusWord_hdual X 𝐑 𝐱) 𝐏𝟎) (O := 𝐎𝐫) 𝐡𝐭𝐮𝐫𝐧𝐬
    (fun off => noDupRef_routeOracleExt _ _ _ _ _ _ _ _ _ _ _ _ _ off) (Os := 𝐎𝐫) 𝐡𝐭𝐮𝐫𝐧𝐬 hnLoc hnLeaf hties hnStrip
    (routeLocLP_run _ _) (routeStripLP_run _ _) (isIslandC (coreCloseL 𝐤)) HOUT hpf

end Open

end SymPlGH.Paper.Section14Record
