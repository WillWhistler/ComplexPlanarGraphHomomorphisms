module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupEntries
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupRecordKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupValuePrograms
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupProbeMat
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputsPrinter
public import SymPlGH.Paper.Section14RecordPlusEntryCouponOutputs
public import SymPlGH.Even.Direct.Cut.CutPositionsRouteW
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoExprInputsP
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitStrip

/-!
# The premises of the data of an entry of `D⁺` at a tuple at a record (Lemma 14.43)

When the input prints the evaluation expression of a covered well-typed record with the decorated program of its walk
with the input references (`Record.privP0I`), and the inner printer prints it with the copies (`Record.privP0C`), the
premises of the data of an entry of `D⁺` at a tuple with the island-core entries of the walk hold
(`plusTupKitEntries_holds`): the oracle table is printed by `privTurnsP`, the input table by `inputsInsP`, the
values by the value programs at a printed list of values, the slots, the leaves and the datum letters by their fixed
programs, and every premise is discharged at the record and at a tuple of the domain.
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

set_option maxHeartbeats 4000000 in
/-- **The premises of the data of an entry of `D⁺` at a tuple at a record** (Lemma 14.43): `PlusTupKitEntries` at the
evaluation expression of a covered well-typed record whose run outcomes are reached, printed with the decorated
program of its walk with the input references, at a tuple of the domain, with the oracle table printed by
`privTurnsP`, the input table by `inputsInsP` at the printer with the copies, and the values read off a printed list of
values (`valListP`). -/
def plusTupKitEntries_holds (wl : ℕ → Word) (K : RecordKit) (varOf : ℕ → ℕ) (r : Record)
    (hcov : r.Covered 𝐂𝐚𝐭 K) (hwt : r.WellTyped K)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (hflat : (𝐂𝐚𝐭).flat r.program = flatD wl r.program)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false) (hb : Backward r.program)
    (hsome : ∀ i, Record.specNode r i = true →
      ((𝐂𝐚𝐭.nodePlus r.program (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) 𝐒𝐭) K (r.exprLegs K)
          (fun _ => none) i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode 𝐂𝐚𝐭 𝐄𝐯 K (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) 𝐒𝐭) r (r.exprLegs K) (fun _ => none) i
          (r.exprs.getD i (.cup 0))).isSome))
    (hsP : ((evalFrom 𝐂𝐚𝐭 𝐄𝐯 K (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) 𝐒𝐭) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((𝐂𝐚𝐭.plusFrom r.program (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) 𝐒𝐭) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE : CExpr.expandVars 𝐗 (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K 𝐒𝐭 r).2 =
      some (⟨[], [], E₀⟩, ps₀))
    (s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) (Ks : ℕ) (hKs : 1 ≤ Ks)
    (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hGx : ∀ i, ∃ j, Gx j = plusGateFam X 𝐑 𝐱 i)
    (x : Ctx)
    (hrun : exprDecoP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K 𝐒𝐭 r).2,
      Record.privP0I 𝐂𝐚𝐭 𝐄𝐯 wl K 𝐒𝐭 𝐬𝐥 𝐝𝐥 varOf r))
    (edP : Program Ctx (CExpr (plusRD X 𝐑 𝐱).signature × DecoProgram) cb (prodBitEncoding compressBits decoProgramBits))
    (hed : edP.run x = ((Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K 𝐒𝐭 r).2, Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K 𝐒𝐭 𝐬𝐥 𝐝𝐥 varOf r))
    (wsP : Program (Ctx × List (Fin 𝐝)) WordProgram 𝐂𝐘 (listBitEncoding wordNodeBits))
    (BaseP : Program (Ctx × List (Fin 𝐝)) ℕ 𝐂𝐘 NB)
    (cbP : Program (ℕ × (Ctx × List (Fin 𝐝))) ℕ (prodBitEncoding NB 𝐂𝐘) NB)
    (pdP : Program (Ctx × List (Fin 𝐝)) ℕ 𝐂𝐘 NB) (dvP : Program (Ctx × List (Fin 𝐝)) (List 𝐕𝐕) 𝐂𝐘 (listBitEncoding (valB 𝐕𝐕)))
    (cvP : Program (ℕ × (Ctx × List (Fin 𝐝))) 𝐕𝐕 (prodBitEncoding NB 𝐂𝐘) (valB 𝐕𝐕))
    (memP : Program (Ctx × List (Fin 𝐝)) (List 𝐕𝐕) 𝐂𝐘 (listBitEncoding (valB 𝐕𝐕)))
    (z : Fin ps₀.length → Fin 𝐝)
    (hwsP : wsP.run (x, List.ofFn z) = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r)
    (hbase : BaseP.run (x, List.ofFn z) = 𝐏𝐝.length)
    (hcb : ∀ off, cbP.run (off, (x, List.ofFn z)) = Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K 𝐒𝐭 𝐬𝐥 𝐝𝐥 varOf r off)
    (hd : (𝐝𝐨𝐦).run (x, List.ofFn z) = true) :=
  have hold := kit_oldWords X B V r.program
  have hc := rec_hc (X := X) (B := B) (V := V) (cb := cb) (exprDecoP := exprDecoP) K 𝐒𝐭 r x hrun
  have hws := rec_hws (X := X) (B := B) (V := V) (cb := cb) (exprDecoP := exprDecoP) wl K 𝐒𝐭 varOf r hflat x hrun
  have hE₀ := rec_hE₀ (X := X) (B := B) (V := V) (cb := cb) (exprDecoP := exprDecoP) wl K 𝐒𝐭 varOf r hflat hwt hcov
    x hrun hE
  have htok : 𝐭𝐨𝐤𝐏.run (x, List.ofFn z) = (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K 𝐒𝐭 r).2.tokens := by
    simp only [edToksP, Program.comp_run, projectFirst_run, EvenProg.tokensP_run, hrun]
    rfl
  have hturnsR := rec_turnsP (X := X) (B := B) (V := V) (cb := cb) NT wl K 𝐒𝐭 varOf r hcov
    hold hinP hdec wsP BaseP (CutGraph.routeRailP X) (routeStripLP (routeTable X 𝐑) (routeTable X 𝐑).islandLabel)
    (plusLeafFP X) cbP 𝐭𝐨𝐤𝐏 x (List.ofFn z) hwsP hbase (CutGraph.routeRailProgram_run X)
    (routeStripLP_run (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) (plusLeafFP_run X) hcb htok
  have hins : 𝐢𝐧𝐬𝐏.run (x, List.ofFn z) = inTurns (eraseDecorated (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K 𝐒𝐭 𝐬𝐥 𝐝𝐥 varOf r)) 𝐭𝐫
      (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K 𝐒𝐭 𝐬𝐥 𝐝𝐥 varOf r).length (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K 𝐒𝐭 r).2 := by
    rw [inputsInsP_run, hed]
    rfl
  have hy : (List.ofFn z).length ≤ nVars (exprDecoP.run x).1 := by
    rw [List.length_ofFn]
    exact (CExpr.length_varKinds 𝐗 _ _ hE₀).ge
  PlusTupKitEntries X B V Gx Γ k val hval cb (fun x => eraseDecorated (exprDecoP.run x).2) (fun x => (exprDecoP.run x).1)
    exprDecoP letterP letter_run NT K r hcov hold hinP hdec (Record.fwdOut 𝐂𝐚𝐭 K r) 𝐒𝐭 s₀ 𝐃𝐩.K _ _ Ks hKs Cp finite
    hGx (plusSlot0 X B V) (plusSlot0_val X B V) (plusLoP X B V) (plusLoP_run X B V)
    (privTupVzP X B V cb 𝐋𝐯𝐏) (privTupKappaP X B V cb letterP letter_run 𝐋𝐯𝐏 𝐭𝐨𝐤𝐏 𝐰𝐬𝐏 𝐩𝐝𝐏)
    (privTupMarksP X B V cb 𝐭𝐨𝐤𝐏) 𝐭𝐮𝐫𝐧𝐬𝐏 𝐢𝐧𝐬𝐏 (privTupTvP X B V cb 𝐋𝐯𝐏 𝐌𝐏) inputsIvP (plusLeafFP X)
    (plusLeafFP_run X) (privTupVals₀ X B V) (fun _ => rfl) x (List.ofFn z) hc hws hE₀ hy
    ⟨plusMatP X 𝐑 𝐱, kit_probeHypsAt X B V Gx Γ k val hval cb (fun x => eraseDecorated (exprDecoP.run x).2)
      (fun x => (exprDecoP.run x).1) exprDecoP letterP letter_run NT Cp finite K r hcov hold hinP
      (Record.fwdOut 𝐂𝐚𝐭 K r) 𝐒𝐭 (plusSlot0 X B V) _ _ _ _ _ (plusLeafFP X) (privTupVals₀ X B V) x (List.ofFn z) hc hws
      _ (plusCouponOutLS_letters X 𝐑 𝐱)⟩
    (rec_hN_outcomes (X := X) (B := B) (V := V) (cb := cb) (exprDecoP := exprDecoP) (letterP := letterP)
      (letter_run := letter_run) NT wl K 𝐒𝐭 varOf r hcov hwt hold
      hinP hdec hflat hK hb rfl hsome hsP hsQ hbelow (plusSlot0 X B V)
      (privTupVzP X B V cb 𝐋𝐯𝐏) (privTupKappaP X B V cb letterP letter_run 𝐋𝐯𝐏 𝐭𝐨𝐤𝐏 𝐰𝐬𝐏 𝐩𝐝𝐏)
      (privTupMarksP X B V cb 𝐭𝐨𝐤𝐏) 𝐭𝐮𝐫𝐧𝐬𝐏 𝐢𝐧𝐬𝐏 (privTupTvP X B V cb 𝐋𝐯𝐏 𝐌𝐏) inputsIvP (plusLeafFP X) (plusLeafFP_run X)
      (privTupVals₀ X B V) x (List.ofFn z) hrun hturnsR hE₀ hins (plusSlot0_val X B V) z rfl hd)
    (rec_hCap_outcomes (X := X) (B := B) (V := V) (cb := cb) (exprDecoP := exprDecoP) NT wl K 𝐒𝐭 varOf r hcov hwt hold
      hinP hdec hflat hK hb rfl hsome hsP hsQ hbelow (plusSlot0 X B V)
      (privTupVzP X B V cb 𝐋𝐯𝐏) (privTupKappaP X B V cb letterP letter_run 𝐋𝐯𝐏 𝐭𝐨𝐤𝐏 𝐰𝐬𝐏 𝐩𝐝𝐏)
      (privTupMarksP X B V cb 𝐭𝐨𝐤𝐏) 𝐭𝐮𝐫𝐧𝐬𝐏 𝐢𝐧𝐬𝐏 (privTupTvP X B V cb 𝐋𝐯𝐏 𝐌𝐏) inputsIvP (plusLeafFP X) (plusLeafFP_run X)
      (privTupVals₀ X B V) x (List.ofFn z) hrun hturnsR hE₀ hins)
    (kit_hTL (X := X) (B := B) (V := V) (cb := cb) (exprDecoP := exprDecoP) NT K r hcov hold hinP hdec
      (Record.fwdOut 𝐂𝐚𝐭 K r) 𝐒𝐭 x (List.ofFn z) hc hws)
    (rec_hSR_outcomes (X := X) (B := B) (V := V) (cb := cb) (exprDecoP := exprDecoP) NT wl K 𝐒𝐭 varOf r hcov hwt hold
      hinP hdec hflat hK hb rfl hsome hsP hsQ hbelow (plusSlot0 X B V)
      (privTupVzP X B V cb 𝐋𝐯𝐏) (privTupKappaP X B V cb letterP letter_run 𝐋𝐯𝐏 𝐭𝐨𝐤𝐏 𝐰𝐬𝐏 𝐩𝐝𝐏)
      (privTupMarksP X B V cb 𝐭𝐨𝐤𝐏) 𝐭𝐮𝐫𝐧𝐬𝐏 𝐢𝐧𝐬𝐏 (privTupTvP X B V cb 𝐋𝐯𝐏 𝐌𝐏) inputsIvP (plusLeafFP X) (plusLeafFP_run X)
      (privTupVals₀ X B V) x (List.ofFn z) hrun hturnsR hE₀ (plusSlot0_val X B V))
    le_rfl
    (rec_hlet_outcomes (X := X) (B := B) (V := V) (cb := cb) (exprDecoP := exprDecoP) NT wl K 𝐒𝐭 varOf r hcov hwt hold
      hinP hdec hflat hK hb rfl hsome hsP hsQ hbelow (plusSlot0 X B V)
      (privTupVzP X B V cb 𝐋𝐯𝐏) (privTupKappaP X B V cb letterP letter_run 𝐋𝐯𝐏 𝐭𝐨𝐤𝐏 𝐰𝐬𝐏 𝐩𝐝𝐏)
      (privTupMarksP X B V cb 𝐭𝐨𝐤𝐏) 𝐭𝐮𝐫𝐧𝐬𝐏 𝐢𝐧𝐬𝐏 (privTupTvP X B V cb 𝐋𝐯𝐏 𝐌𝐏) inputsIvP (plusLeafFP X) (plusLeafFP_run X)
      (privTupVals₀ X B V) x (List.ofFn z) hrun hturnsR hE₀)
    (rec_hone_outcomes (X := X) (B := B) (V := V) (cb := cb) (exprDecoP := exprDecoP) NT wl K 𝐒𝐭 varOf r hcov hwt hold
      hinP hdec hflat hK hb rfl hsome hsP hsQ hbelow (plusSlot0 X B V)
      (privTupVzP X B V cb 𝐋𝐯𝐏) (privTupKappaP X B V cb letterP letter_run 𝐋𝐯𝐏 𝐭𝐨𝐤𝐏 𝐰𝐬𝐏 𝐩𝐝𝐏)
      (privTupMarksP X B V cb 𝐭𝐨𝐤𝐏) 𝐭𝐮𝐫𝐧𝐬𝐏 𝐢𝐧𝐬𝐏 (privTupTvP X B V cb 𝐋𝐯𝐏 𝐌𝐏) inputsIvP (plusLeafFP X) (plusLeafFP_run X)
      (privTupVals₀ X B V) x (List.ofFn z) hrun hturnsR hE₀)
    rfl rfl


/-- The printer of the evaluation expression with the copies, from its parts. -/
local notation "𝐞𝐝𝐏" => privExprDecoP (P := plusDataKit X B V) cP labP PdP islP wsR csP clabP ssP
/-- The printer of the evaluation expression with the input references, from its parts. -/
local notation "𝐞𝐝𝐈" => privExprDecoInP 𝐂𝐚𝐭 cP labP PdP islP wsR lab0P labYP csP clabP ssP

set_option maxHeartbeats 4000000 in
/-- **The premises of the data of an entry of `D⁺` at a tuple at a record, printed from the parts of the expression**
(Lemma 14.43): `plusTupKitEntries_holds` on the encoding of the record, at the printer of the evaluation expression
with the input references (`privExprDecoInP`), the input table read at the printer with the copies
(`privExprDecoP`), and the oracle table reading the evaluation program off the printer of its words. -/
def plusTupKitEntries_printed (wl : ℕ → Word) (K : RecordKit) (varOf : ℕ → ℕ) (r : Record)
    (hcov : r.Covered 𝐂𝐚𝐭 K) (hwt : r.WellTyped K)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ B.decs sg.1)
    (hflat : (𝐂𝐚𝐭).flat r.program = flatD wl r.program)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false) (hb : Backward r.program)
    (hsome : ∀ i, Record.specNode r i = true →
      ((𝐂𝐚𝐭.nodePlus r.program (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) 𝐒𝐭) K (r.exprLegs K)
          (fun _ => none) i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode 𝐂𝐚𝐭 𝐄𝐯 K (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) 𝐒𝐭) r (r.exprLegs K) (fun _ => none) i
          (r.exprs.getD i (.cup 0))).isSome))
    (hsP : ((evalFrom 𝐂𝐚𝐭 𝐄𝐯 K (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) 𝐒𝐭) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((𝐂𝐚𝐭.plusFrom r.program (𝐂𝐚𝐭.stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) 𝐒𝐭) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    {E₀ : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps₀ : List ℕ}
    (hE : CExpr.expandVars 𝐗 (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r) (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K 𝐒𝐭 r).2 =
      some (⟨[], [], E₀⟩, ps₀))
    (s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) (Ks : ℕ) (hKs : 1 ≤ Ks)
    (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hGx : ∀ i, ∃ j, Gx j = plusGateFam X 𝐑 𝐱 i)
    (cP : Program Record (CExpr (plusRD X 𝐑 𝐱).signature) recordData compressBits)
    (labP lab0P labYP : Program (EX Record) (ℕ × ℕ) (EXB recordData) LabB)
    (PdP : Program Record DecoProgram recordData decoProgramBits) (islP wsR : Program Record WordProgram recordData WPB)
    (csP : Program Record (List (ℕ × Word)) recordData CsB)
    (clabP : Program ((ℕ × ℕ) × Record) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB NB) recordData) LabB)
    (ssP : Program Record (List (ℕ × (ℕ × Bool))) recordData (listBitEncoding SsB))
    (hc : cP.run r = (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K 𝐒𝐭 r).2)
    (hPd : PdP.run r = Record.privPlusDeco 𝐂𝐚𝐭 wl K varOf r) (hisl : islP.run r = Record.privIsl 𝐂𝐚𝐭 𝐄𝐯 K r)
    (hwsR : wsR.run r = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r)
    (hlab : ∀ e ∈ wordNodesFrom (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K 𝐒𝐭 r).2 0 0,
      labP.run ((e.1, e.2.1, nodeTok e.2.2), r) = Record.privExtraLab 𝐂𝐚𝐭 𝐄𝐯 K 𝐒𝐭 varOf r e)
    (hcs : csP.run r = Record.privCores 𝐂𝐚𝐭 𝐄𝐯 K 𝐒𝐭 𝐬𝐥 𝐝𝐥 r)
    (hclab : ∀ cw ∈ Record.privCores 𝐂𝐚𝐭 𝐄𝐯 K 𝐒𝐭 𝐬𝐥 𝐝𝐥 r, ∀ k < cw.2.length,
      clabP.run ((cw.1, k), r) = Record.privCopyLab 𝐂𝐚𝐭 𝐄𝐯 wl K 𝐒𝐭 𝐬𝐥 𝐝𝐥 varOf r cw.1 k)
    (hss : ssP.run r = Record.privStripCores 𝐂𝐚𝐭 𝐄𝐯 K 𝐒𝐭 𝐬𝐥 r)
    (h0 : ∀ e ∈ wordNodesFrom (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K 𝐒𝐭 r).2 0 0,
      lab0P.run ((e.1, e.2.1, nodeTok e.2.2), r) = Record.privInLab 𝐂𝐚𝐭 𝐄𝐯 wl K 𝐒𝐭 varOf r e.1 e.2.1 0)
    (hY : ∀ e ∈ wordNodesFrom (Record.evalWith 𝐂𝐚𝐭 𝐄𝐯 K 𝐒𝐭 r).2 0 0, ∀ a b,
      (eraseDecorated (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K 𝐒𝐭 𝐬𝐥 𝐝𝐥 varOf r)).getD (nodeTok e.2.2).2.2.1.1 .empty = .cat a b →
        labYP.run ((e.1, e.2.1, nodeTok e.2.2), r) = Record.privInLab 𝐂𝐚𝐭 𝐄𝐯 wl K 𝐒𝐭 varOf r e.1 e.2.1
          ((eraseDecorated (Record.privP0C 𝐂𝐚𝐭 𝐄𝐯 wl K 𝐒𝐭 𝐬𝐥 𝐝𝐥 varOf r)).word a).length)
    (BaseP : Program (Record × List (Fin 𝐝)) ℕ (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝))) NB)
    (cbP : Program (ℕ × (Record × List (Fin 𝐝))) ℕ
      (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))) NB)
    (pdP : Program (Record × List (Fin 𝐝)) ℕ (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝))) NB)
    (dvP : Program (Record × List (Fin 𝐝)) (List 𝐕𝐕) (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (valB 𝐕𝐕)))
    (cvP : Program (ℕ × (Record × List (Fin 𝐝))) 𝐕𝐕
      (prodBitEncoding NB (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))) (valB 𝐕𝐕))
    (memP : Program (Record × List (Fin 𝐝)) (List 𝐕𝐕) (prodBitEncoding recordData (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (valB 𝐕𝐕)))
    (z : Fin ps₀.length → Fin 𝐝)
    (hbase : BaseP.run (r, List.ofFn z) = 𝐏𝐝.length)
    (hcb : ∀ off, cbP.run (off, (r, List.ofFn z)) = Record.privCopyBase 𝐂𝐚𝐭 𝐄𝐯 wl K 𝐒𝐭 𝐬𝐥 𝐝𝐥 varOf r off)
    (hd : (plusDomP (𝐓𝐋𝐔) 𝐗 letterP letter_run (𝐫𝐝) (𝐜𝐨𝐝𝐞)
      (fun k ρ => (𝐑𝐓).LiftNatural (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (𝐦𝐚𝐭)
        (plusTwist X 𝐑 𝐱) ρ k) 𝐞𝐝𝐈).run (r, List.ofFn z) = true) :=
  plusTupKitEntries_holds X B V Gx Γ k val hval recordData 𝐞𝐝𝐈 letterP letter_run NT wl K varOf r hcov hwt hinP
    hdec hflat hK hb hsome hsP hsQ hbelow hE s₀ Ks hKs Cp finite hGx r
    (privExprDecoInP_run 𝐂𝐚𝐭 𝐄𝐯 wl K 𝐒𝐭 varOf cP labP PdP islP wsR lab0P labYP csP clabP ssP 𝐬𝐥 𝐝𝐥 r hc hPd hisl
      hwsR hlab hcs hclab hss h0 hY) (𝐞𝐝𝐏 : Program Record (CExpr (plusRD X 𝐑 𝐱).signature × DecoProgram) recordData
      (prodBitEncoding compressBits decoProgramBits))
    (privExprDecoP_run 𝐂𝐚𝐭 𝐄𝐯 wl K 𝐒𝐭 varOf cP labP 𝐬𝐥 𝐝𝐥 PdP islP wsR csP clabP ssP r hc hPd hisl hwsR hlab hcs
      hclab hss)
    (wsR.comp (projectFirst _ _)) BaseP cbP pdP dvP cvP memP z (by rw [Program.comp_run, projectFirst_run]; exact hwsR)
    hbase hcb hd


end Open

end SymPlGH.Paper.Section14Record
