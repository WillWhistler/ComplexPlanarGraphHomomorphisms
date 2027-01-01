module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupIslandHook
public import SymPlGH.Paper.Section14RecordPlusEntryPrivKeyedProbeAt
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandsCouponsIn
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryTupleCouponSel

/-!
# The probe hypotheses of the walk of an entry of `D⁺` at a tuple at the coupon matrix of the islands (Lemma 14.43)

At the kit, at the evaluation expression of a covered record with old flattened words read off the input, over a word
program extending the program of the evaluation, at a finite raw type of the cyclic presentation: the keyed handles of
the island data at the coupon matrix of the islands (`plusLH`, `plusSH`, `plusPH`) satisfy the hypotheses of the probe
evaluator at the lifts at that matrix and at the lesser of the key bound of the island data and the bound of the ports
of the islands, the leaves carry the top label `1` at every labelling consistent at that matrix, and every coupon of an
island core reached by the walk has the same matrix there and in `D⁺` (`kit_probeHypsAt`).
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

/-- The condition of the oracle at the strips: the strips read in pairs with their references. -/
local notation "𝐐𝐫" => fun g σ => StripPairW (eraseDecorated (exprDecoP.run x).2) 𝐃𝐩.stripL g (DecoSel.den 𝐏𝐓 𝐃𝐓 σ) ∧
  StripRefAt (eraseDecorated (exprDecoP.run x).2) 𝐏𝐓 (fun y => routeUntyped X 𝐑 (𝐃𝐓.lo y)) 𝐃𝐩.stripL 𝐃𝐩.stripOf g σ
/-- The bound of the probe evaluator. -/
local notation "𝐊𝟎" => min (𝐃𝐩.keyK (routeRail X)) (plusIslandK X 𝐑 𝐱)

set_option linter.unusedSectionVars false in
include wsOf cOf letterP letter_run in
set_option maxHeartbeats 4000000 in
/-- **The probe hypotheses of the walk of an entry of `D⁺` at the coupon matrix of the islands** (the premise of the probe
hypotheses at an auxiliary coupon matrix of `PlusTupKitStrip`, at `plusMatP`; Lemma 14.43): at a finite raw type
of the cyclic presentation, at the evaluation expression of a covered record with old flattened words and legs in its
program read off the input, over a word program extending the program of the evaluation,
* the keyed handles `plusLH`, `plusSH`, `plusPH` satisfy the hypotheses of the probe evaluator at the lifts at the
  coupon matrix of the islands and the bound `min keyK plusIslandK` (`RouteIslandC.keptProbeHypsL_coreAt`: the tables
  of the ledger hold the local matrices of the closure and local entries, `plusIsland_localEx`, of the gates at their
  labels, `plusGateLabelsAt_specP`, and of the identities, represent the probe rows of the leaves,
  `plusIsland_leafFx`, and of the identities of one letter, and hold the bank of the probe rows of the islands,
  `plusIslandProbeRowBankL`; the word nodes have their labels fixed by their reader slots, `plusIsland_slotsFixL`);
* the leaves carry the top label `1` at every labelling consistent at the coupon matrix of the islands (`privHtop`,
  `liftConsistentNode_of_keptOrZero`);
* every coupon of an island core reached by the walk has the same matrix in the coupon matrix of the islands and in
  `D⁺` (`kit_islandCouponsIn`). -/
theorem kit_probeHypsAt (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (K : RecordKit) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hinP : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (sel starts : ℕ → ℕ → ℕ → Bool)
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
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
    (leafFP : Program ℕ Bool NB BB) (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (x : Ctx) (ys : List (Fin 𝐝))
    (hc : (exprDecoP.run x).1 = 𝐜𝐄)
    (hws : ∃ m, eraseDecorated (exprDecoP.run x).2 = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m)
    (couponOutL : 𝐇 → Fin (plusRD X 𝐑 𝐱).signature.coupons → 𝐑𝐓.Perms → TSel 𝐫𝐝 → TSel 𝐫𝐝)
    (couponLetters : ∀ ρ k g (tu : TSel 𝐫𝐝), tu.letters = (plusRD X 𝐑 𝐱).signature.input k →
      (couponOutL ρ k g tu).letters = (plusRD X 𝐑 𝐱).signature.output k) :
    ProbeHypsL 𝐜𝐨𝐝𝐞 (readerCount_le_textLabelCount 𝐑𝐓) (plusReaders_le X 𝐑 𝐱) 𝐎𝐏 𝐖𝐒
        (turnCoords 𝐗𝐑 (letterCupOf (R := plusRD X 𝐑 𝐱) (plusCore X 𝐑 𝐱).lo 𝐡𝐝₀) 𝐖𝐒) (decoAlg 𝐏𝐓 𝐃𝐓) (𝐓𝐋𝐔).σ 𝐀𝐑𝐓 𝐏𝐭
        (isLocalC (coreCloseL 𝐤) (coreLocalL 𝐤)) (isStripC (coreStripL 𝐤)) (isLeafC (coreLeafL 𝐤))
        (plusLH X B V Gx Γ k val hval cb exprDecoP NT slot0 vzP kappaP marksProgram turnsProgram tvP leafFP vals₀ x ys)
        (plusSH X B V Gx Γ k val hval cb exprDecoP NT slot0 vzP kappaP marksProgram turnsProgram tvP leafFP vals₀ x ys)
        (plusPH X B V Gx Γ k val hval cb exprDecoP NT slot0 vzP kappaP marksProgram turnsProgram tvP leafFP vals₀ x ys)
        𝐗𝐑 𝐎𝐫 𝐐𝐫 𝐊𝟎 𝐂𝐨𝐧𝐬 ((𝐓𝐋𝐔).outSelL 𝐫𝐝 𝐡𝐫 couponOutL) (fun w l => (𝐓𝐋𝐔).word w l)
        (fun tw l => (𝐓𝐋𝐔).selWord 𝐫𝐝 𝐡𝐫 tw l) 𝐩𝐫𝐨𝐰 𝐥𝐦𝐚𝐭 ∧
      (∀ c : CExpr (plusRD X 𝐑 𝐱).signature, SymPlGH.Evaluation.Odd.Record.IsLeafC c → (∀ k, c ≠ .occ k) →
        ∀ {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}, CExpr.expandVars 𝐗𝐑 𝐖𝐒 c = some (E, ps) →
        ∀ (ρ : 𝐇) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels 𝐑𝐓.Perms 𝐫𝐝 E.2.2), 𝐂𝐨𝐧𝐬 ρ E.2.2 ℓ →
          SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1) ∧
      (∀ c', RouteWalkNode (fun _ => false) (isIslandC (coreCloseL 𝐤)) (exprDecoP.run x).1 c' →
        IsEvalLeaf (fun _ => false) (isIslandC (coreCloseL 𝐤)) c' → isIslandC (coreCloseL 𝐤) c' = true →
        ∀ {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}, CExpr.expandVars 𝐗 𝐖𝐒 c' = some (E, ps) →
          Bend.CouponsIn (fun k => plusMatP X 𝐑 𝐱 k = 𝐦𝐚𝐭 k) E.2.2) := by
  have hKZ := fun (ρ : 𝐇) {u v : List (Fin (plusRD X 𝐑 𝐱).letters)}
      (e₁ : SymPlGH.Evaluation.Odd.Record.Expr (plusRD X 𝐑 𝐱).signature u v) ℓ =>
    𝐑𝐓.liftConsistentNode_of_keptOrZero (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱))
      𝐦𝐚𝐭 𝐦𝐏 (plusTwist X 𝐑 𝐱) (plusAct X 𝐑 𝐱) 𝐫𝐝 (plusMatP_keptOrZero X 𝐑 𝐱) ρ e₁ ℓ
  have hI := plusPtAt_island X 𝐑 𝐱 Gx val hval
  have hB := plusPtAt_islandBank X 𝐑 𝐱 Gx val hval (plusIslandProbeRowBankL X 𝐑 𝐱 Cp finite _)
  have hspec := fun a Q => plusGateLabelsAt_specP X B V NT a Q
  refine ⟨?_, fun c hcl hne E ps hE ρ ℓ hcons => privHtop X 𝐑 𝐱 𝐃𝐩 𝐖𝐒 c hcl hne
    (𝐃𝐩.expandVars_kept_leaf (routeRail X) 𝐖𝐒 c hcl hE) ρ ℓ (by have h := hKZ ρ _ ℓ hcons; unfold plusAct at h; exact h),
    ?_⟩
  · refine 𝐃𝐩.keptProbeHypsL_coreAt (routeRail X) (act := plusAct X 𝐑 𝐱) (hreaders := 𝐡𝐫)
      (fun t => by unfold plusAct; with_unfolding_all exact copySlotConj_apply_one _ _ t) (plusMLs X 𝐑 𝐱) 𝐦𝐏
      (plusMatP_keptOrZero X 𝐑 𝐱) (plusTwist_laws X 𝐑 𝐱) (plusTwistsLetters X 𝐑 𝐱) (plusTwistsReaders X 𝐑 𝐱)
      (routeUntyped X 𝐑) (fun b => (plusUntyped_readerCountT X 𝐑 𝐱 b).symm) 𝐏𝐓 𝐃𝐓 𝐏𝐭 𝐰𝐭 𝐊𝟎 (min_le_left _ _)
      (fun l us vs e' hl he => ?_) 𝐜𝐨𝐝𝐞 (readerCount_le_textLabelCount 𝐑𝐓) (plusReaders_le X 𝐑 𝐱) 𝐖𝐒 𝐀𝐑𝐓 𝐎𝐫
      (fun g σ => StripPairW 𝐖𝐒 𝐃𝐩.stripL g (DecoSel.den 𝐏𝐓 𝐃𝐓 σ)) couponOutL couponLetters
      (fun c h₁ h₂ _ _ hE ρ ℓ hcl => privHtop X 𝐑 𝐱 𝐃𝐩 𝐖𝐒 c h₁ h₂ hE ρ ℓ (by unfold plusAct at hcl; exact hcl))
      (plusIsland_slotsFixL X B V NT 𝐖𝐒 𝐜𝐨𝐝𝐞 (plusReaders_le X 𝐑 𝐱)
        (readerCount_le_textLabelCount 𝐑𝐓)) (plusActsOnSorts X 𝐑 𝐱) 𝐇𝐂
      (plusIsland_hdual X B V NT 𝐃𝐓 rfl)
      𝐠𝐥 (fun ρ a Q ℓg hg => by rw [((hspec a Q).2 ρ).2 ℓg hg]) (fun ρ a Q => ((hspec a Q).2 ρ).1)
      (fun ρ a Q ℓg hg => by rw [((hspec a Q).2 ρ).2 ℓg hg]; exact (hspec a Q).1)
      (fun l us vs e' hl he ρ ℓ h s => ?_)
      (fun c hcl htie E ps hE ρ ℓ h s svw ev col => ?_)
      (fun a Q ρ h s hQ => hI.2.1 a Q ρ h s (hQ.trans (min_le_right _ _)))
      (fun Q ρ h s hQ => hI.2.2.1 Q ρ h s (hQ.trans (min_le_right _ _))) hI.2.2.2.2
      (fun ρ _ _ e₁ ℓ hu h s sv ev hl c => hB ρ e₁ ℓ (hu.trans (by omega)) h s sv ev hl c)
    · obtain ⟨he', -⟩ := 𝐃𝐩.keptTable_some he
      obtain ⟨i, hi⟩ := plusIsland_localEx X B V l us vs e' hl he'
      have hm : plusIslandEx X 𝐑 𝐱 i ∈ plusIslandExL X 𝐑 𝐱 := List.get_mem _ _
      rw [hi] at hm
      have h1 := (plusIslandK_ex X 𝐑 𝐱 hm).2
      rw [List.length_map] at h1
      exact le_min ((𝐃𝐩.hout_route (routeRail X) l us vs e' hl he).trans (le_max_left _ _)) h1
    · obtain ⟨he', -⟩ := 𝐃𝐩.keptTable_some he
      obtain ⟨i, hi⟩ := plusIsland_localEx X B V l us vs e' hl he'
      exact hI.1 _ ⟨i, hi⟩ ρ ℓ h s
    · obtain ⟨i, hi⟩ := plusIsland_leafFx X B V NT 𝐖𝐒 c hcl htie hE
      exact hI.2.2.2.1 _ ⟨i, hi⟩ ρ ℓ h s _ _ col
  · rw [hc]
    exact kit_islandCouponsIn X B V NT K r hcov hold hinP sel starts 𝐖𝐒 hws

end Open

end SymPlGH.Paper.Section14Record
