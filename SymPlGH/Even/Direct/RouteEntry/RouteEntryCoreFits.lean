module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDataRoute
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryHPCore
public import SymPlGH.Even.Direct.Route.RouteKeptBridge
public import SymPlGH.Even.Direct.Route.RouteKeptExpansion

/-!
# The fits and the probe hypotheses of the walk of an entry at the island cores

Lemma 14.37.

At an entry of the route on a ledger and a tuple of codes of the domain, the oracle of the base of the walk fits the
expression with the strip pairs and the strip references at the word coordinates of the expansion
    (`routeEntry_rootFitE`,
`rwOracleFits_strip`, `oracleFits_stripRefAt`); the typed oracle and the oracle of the base agree below the word nodes
(`routeEntry_orE`, `routeOracleExt_of_lt`). Hence every oracle agreeing with the typed oracle below the word nodes fits
    the
expression at the word coordinates of the kept table of the island cores, with the strip references at their strip
labels (`routeEntry_coreFit`): the tables agree at the table nodes of the expression, whose leaves have their output
words among the words of the leaves (`oracleFits_congr_tables`, `RouteIslandC.keptTable_eq`). The hypotheses of the
probe evaluator at the lifts hold at every selection algebra and oracle in the form read by the island cores
(`routeEntry_coreProbeHyps`, `RouteIslandC.keptProbeHypsL_core`).
-/

@[expose] public section


noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits occKeyLBits slotLBits idColLetterBits letterBits eBits)
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

attribute [local instance] Classical.propDecidable

attribute [local irreducible] routeFamPf routeFamCf CExpr.AddrsIn CExpr.PortsMoved respellState finalKt cutReadsOf
  CutReads.build KeyRuns.slpChains
  SymPlGH.Complexity.Structured.Program.restrictInput SymPlGH.Record.fieldedCheckerboardReplayProgram
attribute [local irreducible] Forced routeEntryEnvL

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)

set_option quotPrecheck false
set_option hygiene false

/-- The untyped datum of the route read in the field of its letters. -/
local notation "R₀X" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The letters of the typed names of the route at the lifts. -/
local notation "TX" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
/-- The expansion of the compiled expressions of the route. -/
local notation "XX" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
/-- The lift group of the route. -/
local notation "HX" => Equiv.Perm (ClassVariant D DL DR C)
/-- The number of labels of the text of the route. -/
local notation "dX" => textLabelCount (routeTDatum X)
/-- The readers of the typed letters of the route are those of their untyped letters. -/
local notation "HRX" => routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)
/-- The word programs of the final states of the replay with the readers at the cuts. -/
local notation "WSOF" => fun x => EvenDatumCore.routeWordsC (routeCutsOf X)
  (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
/-- The compressed expressions of the final states of the replay with the readers at the cuts. -/
local notation "COF" => fun x => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X) (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
/-- The lifted record of the route. -/
local notation "RECOF" => fun E ℓ => routeLiftRecord (routeTD X (routeTyping X)) (routePerm X)
  (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping X))
  (twistedResolution (routeTDatum X) (routeTwist X (routeTyping X))) (routeReaders X) (HRX) 1 E ℓ
/-- The typed core of the route. -/
local notation "𝐂" => routeTD X (routeTyping X)
/-- The untyped core of the route. -/
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
/-- The final states of the replay of the design of the route. -/
local notation "𝐩" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
/-- The readers of the letters of the route are positive. -/
local notation "𝐡𝐩" => routeReaders_pos X (routeML X)
/-- The table pieces of the letters of the route. -/
local notation "𝐓𝐏" => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  (routeTableSide X).NT.listOne
/-- The typed letters of the route. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
/-- The typed datum letters of the route. -/
local notation "𝐥𝐨𝐓" => (routeTD X (routeTyping X)).lo
/-- The untyped letters of the route. -/
local notation "𝐮𝐧" => routeUntyped X (routeTyping X)
/-- A typed letter has the readers of its untyped letter. -/
local notation "𝐡𝐮𝐧" => fun b => (routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜 b).symm
/-- The untyped letter of a lift of a letter is the letter. -/
local notation "𝐡𝐮𝐧𝐥𝐨" => routeUntyped_lo X (routeTyping X) 𝐟 𝐜 (routePerm X)
/-- An untyped letter has the readers of its typed letter. -/
local notation "𝐡𝐜𝐔" => routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜
/-- The lifts of a letter have its readers. -/
local notation "𝐡𝐫₀" => routeTD_readerCount_lifted X (routeTyping X) 𝐟 𝐜 (routePerm X)
/-- The expansion of the route with unread rail caps. -/
local notation "XE" => datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜))
  (routeRail X) (routeTableSide X).table
/-- The lifted letters of the route. -/
local notation "TT" => routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀
/-- The coupon image of the lifts of the route. -/
local notation "𝐈𝐌" => (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed
    X.finite) (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun
    _ => rfl))
/-- The coupon outputs of the typed datum of the route by kind. -/
local notation "𝐊𝐂𝐎" => kindCouponOut (routeTDatum X) (routeTD_readerCount_pos X (routeML X))
/-- The coupon outputs at the lifts of the route. -/
local notation "𝐂𝐎𝐋" => (couponOutLOf (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) (routeReaders X)
    (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeUntyped X (routeTyping X)) (fun b =>
    (routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    b).symm) (routeCouponImage (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite)
    (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ =>
    rfl)) (kindCouponOut (routeTDatum X) (routeTD_readerCount_pos X (routeML X))))
/-- The island data of the route at the final states of the replay. -/
local notation "𝐃ᵢ" => routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X)
    (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
    x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)
/-- The compressed programs of the walks. -/
local notation "𝐏𝐟" => routeFamPf X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite)
/-- The expressions of the walks. -/
local notation "𝐜𝐟" => routeFamCf X 𝐩 𝐡𝐩 (routeEnvS X d Cp finite)
/-- The start marks of the walks. -/
local notation "𝐦𝐤𝐟" => routeFamMk X 𝐩
/-- The merged tables of the walks split by kinds. -/
local notation "𝐓𝐦𝐟" => routeFamTm X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite)
/-- The shared words of the walks. -/
local notation "𝐖𝐬𝐟" => routeFamWs X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
/-- The group words of the walks. -/
local notation "𝐖𝐨𝐟" => routeFamWo X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite)
/-- The word coordinates of the walks. -/
local notation "𝐰𝐩𝐟" => routeFamWp X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite)
/-- The readings of the decorations of the walks. -/
local notation "𝐃₀𝐟" => routeFamD₀ X 𝐩 𝐡𝐩
/-- The cut reads of the cut graph at an input. -/
local notation "𝐂𝐑" ξ:max => cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (𝐩 ξ)) 𝐡𝐩 (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
  (respellState (𝐩 ξ)) 𝐓𝐏 (routeEnvSs X d Cp finite ξ) (routeEnvRd X d Cp finite ξ)
/-- The typed input values of the walks. -/
local notation "𝐈𝐫" ξ:max => routeFamIr X (𝐩 ξ) 𝐡𝐩 (𝐂𝐑 ξ) (routeEnvS X d Cp finite ξ) 𝐡𝐫₀
/-- The condition of the walk with the strip oracle values at a tuple of codes, at the input `x`. -/
local notation "𝐐𝐒" Y:max => routeQtS (R₀ := (𝐂₀).datum (𝐟) (𝐜)) (routeLiftedU (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀))
    (routeReaders X) (𝔞) (typedDecoProgram (routeLiftedU (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)) (datumExpansionAt (R :=
    (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide
    X).table)).letterOf (𝐭𝐥) (𝐏𝐟 x)) (rwDT (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀) (routeTwist X (routeTyping X)) (𝔞)
    (routeReaders X) (𝐡𝐫₀) (textLabelCode (routeTDatum X)) (datumExpansionAt (R := (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo
    (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide X).table)) (𝐥𝐨𝐓) (𝐮𝐧) (𝐡𝐜𝐔)
    (routeSlotTwistR X) (𝐏𝐟 x) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐃₀𝐟 x) Y) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜))
    (routeRail X) ((routeTableSide X).table) (eraseDecorated (𝐏𝐟 x)) ((routeTable X (routeTyping X)).transportLabel)
    (readerCount_le_textLabelCount (routeTDatum X)) (textLabelCode (routeTDatum X)) (routeTwist X (routeTyping X))
    (𝐥𝐨𝐓) (𝐭𝐥) (routeReaders_le_textLabelCount X) (𝐰𝐩𝐟 x) (laws := (routeTD_laws X (routeTyping X))) (mat := routeMat
    (𝐂₀) (𝐟) (𝐜)) (rwOr (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀) (routeTwist X (routeTyping X)) (𝔞) (routeReaders X) (𝐡𝐫₀)
    (textLabelCode (routeTDatum X)) (datumExpansionAt (R := (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟)
    (conj := 𝐜)) (routeRail X) ((routeTableSide X).table)) (𝐡𝐫₀) (routeSlotTwistR X) (𝐏𝐟 x) (𝐜𝐟 x) (𝐓𝐦𝐟 x) (𝐖𝐨𝐟 x)
    (𝐰𝐩𝐟 x) Y) ((𝐈𝐫 x) Y) (routeStripOracle (𝐃ᵢ) (eraseDecorated (𝐏𝐟 x)) ((routeTable X (routeTyping
    X)).transportLabel) (typedDecoProgram (routeLiftedU (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)) (datumExpansionAt (R :=
    (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide
    X).table)).letterOf (𝐭𝐥) (𝐏𝐟 x)) (rwDT (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀) (routeTwist X (routeTyping X)) (𝔞)
    (routeReaders X) (𝐡𝐫₀) (textLabelCode (routeTDatum X)) (datumExpansionAt (R := (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo
    (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide X).table)) (𝐥𝐨𝐓) (𝐮𝐧) (𝐡𝐜𝐔)
    (routeSlotTwistR X) (𝐏𝐟 x) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐃₀𝐟 x) Y) (rwOr (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀) (routeTwist X
    (routeTyping X)) (𝔞) (routeReaders X) (𝐡𝐫₀) (textLabelCode (routeTDatum X)) (datumExpansionAt (R := (𝐂₀).datum (𝐟)
    (𝐜)) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide X).table)) (𝐡𝐫₀)
    (routeSlotTwistR X) (𝐏𝐟 x) (𝐜𝐟 x) (𝐓𝐦𝐟 x) (𝐖𝐨𝐟 x) (𝐰𝐩𝐟 x) Y))
/-- The typed oracle of the walk at a tuple of codes, at the input `x`. -/
local notation "𝐎𝐑" Y:max => rwOr (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀) (routeTwist X (routeTyping X)) (𝔞) (routeReaders X)
    (𝐡𝐫₀) (textLabelCode (routeTDatum X)) (datumExpansionAt (R := (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo (𝐂₀.lo_dual_datum (f :=
    𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide X).table)) (𝐡𝐫₀) (routeSlotTwistR X) (𝐏𝐟 x) (𝐜𝐟 x) (𝐓𝐦𝐟 x) (𝐖𝐨𝐟 x)
    (𝐰𝐩𝐟 x) Y
/-- The typed letter of a dual is the dual of the typed letter. -/
local notation "𝐡𝐝𝐮" => routeWord_hdual X
/-- The datum letter of a typed letter is the lift of its letter. -/
local notation "𝐡𝐥𝐨" => routeWord_hlo X
/-- The typed decorated program of the walk at the input `x`. -/
local notation "𝐏𝐓" => typedDecoProgram (routeLiftedU (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)) (datumExpansionAt (R :=
    (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide
    X).table)).letterOf (𝐭𝐥) (𝐏𝐟 x)
/-- The typed reading of the walk at a tuple of codes, at the input `x`. -/
local notation "𝐃𝐓" Y:max => rwDT (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀) (routeTwist X (routeTyping X)) (𝔞) (routeReaders X)
    (𝐡𝐫₀) (textLabelCode (routeTDatum X)) (datumExpansionAt (R := (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo (𝐂₀.lo_dual_datum (f :=
    𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide X).table)) (𝐥𝐨𝐓) (𝐮𝐧) (𝐡𝐜𝐔) (routeSlotTwistR X) (𝐏𝐟 x) (𝐜𝐟 x) (𝐦𝐤𝐟
    x) (𝐖𝐬𝐟 x) (𝐃₀𝐟 x) Y
/-- The domain of the entry at a tuple of codes, at the input `x`. -/
local notation "𝐑𝐃" Y:max => RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => ((𝐂).datum (𝐟)
    (𝐜)).LiftNatural (routeTD_laws X (routeTyping X)) (routeLiftedU (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)).dim (routeLiftedU
    (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)).σ ((routeLiftedU (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)).passage (routeTD_laws X
    (routeTyping X))) (routeMat (𝐂₀) (𝐟) (𝐜)) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU (𝐂)
    (𝐟) (𝐜) (routePerm X) (𝐂₀)) (datumExpansionAt (R := (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj
    := 𝐜)) (routeRail X) ((routeTableSide X).table)) (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) Y
/-- The oracle of the base of the walk at a tuple of codes, at the input `x` (`routeBaseOr`). -/
local notation "𝐎𝐄" Y:max => routeBaseOr X (𝐏𝐟 x) (𝐜𝐟 x) (𝐓𝐦𝐟 x) (𝐖𝐨𝐟 x) (fun l => LT.leafFlagP.run l) Y
/-- The input oracle of the base of the walk at a tuple of codes, at the input `x` (`routeBaseIr`). -/
local notation "𝐈𝐄" Y:max => routeBaseIr X (𝐏𝐟 x) (𝐜𝐟 x) (routeFamInputMerged X (𝐩 x) 𝐡𝐩 (𝐂𝐑 x) (routeEnvS X d Cp
    finite x)) Y
/-- The condition of the walk with the strip oracle values at the oracles of the base, at a tuple of codes. -/
local notation "𝐐𝐄" Y:max => routeQtS (R₀ := (𝐂₀).datum (𝐟) (𝐜)) (routeLiftedU (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀))
    (routeReaders X) (𝔞) (typedDecoProgram (routeLiftedU (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)) (datumExpansionAt (R :=
    (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide
    X).table)).letterOf (𝐭𝐥) (𝐏𝐟 x)) (rwDT (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀) (routeTwist X (routeTyping X)) (𝔞)
    (routeReaders X) (𝐡𝐫₀) (textLabelCode (routeTDatum X)) (datumExpansionAt (R := (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo
    (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide X).table)) (𝐥𝐨𝐓) (𝐮𝐧) (𝐡𝐜𝐔)
    (routeSlotTwistR X) (𝐏𝐟 x) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐃₀𝐟 x) Y) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜))
    (routeRail X) ((routeTableSide X).table) (eraseDecorated (𝐏𝐟 x)) ((routeTable X (routeTyping X)).transportLabel)
    (readerCount_le_textLabelCount (routeTDatum X)) (textLabelCode (routeTDatum X)) (routeTwist X (routeTyping X))
    (𝐥𝐨𝐓) (𝐭𝐥) (routeReaders_le_textLabelCount X) (𝐰𝐩𝐟 x) (laws := (routeTD_laws X (routeTyping X))) (mat := routeMat
    (𝐂₀) (𝐟) (𝐜)) (𝐎𝐄 Y) (𝐈𝐄 Y) (routeStripOracle (𝐃ᵢ) (eraseDecorated (𝐏𝐟 x)) ((routeTable X (routeTyping
    X)).transportLabel) (typedDecoProgram (routeLiftedU (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)) (datumExpansionAt (R :=
    (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide
    X).table)).letterOf (𝐭𝐥) (𝐏𝐟 x)) (rwDT (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀) (routeTwist X (routeTyping X)) (𝔞)
    (routeReaders X) (𝐡𝐫₀) (textLabelCode (routeTDatum X)) (datumExpansionAt (R := (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo
    (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide X).table)) (𝐥𝐨𝐓) (𝐮𝐧) (𝐡𝐜𝐔)
    (routeSlotTwistR X) (𝐏𝐟 x) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐃₀𝐟 x) Y) (𝐎𝐄 Y))
/-- The local hook program of the island cores at probe tables (`EvenProg.locHPKL`). -/
local notation "𝐋𝐎𝐂" PT₀:max => EvenProg.locHPKL LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (HX) (dX)
    (readerCount_le_textLabelCount (routeTDatum X)) PT₀ (textLabelCode (routeTDatum X))
    (routeReaders_le_textLabelCount X) (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable) ((EvenProg.scalarLedgerOps Γ
    k).wt) ((TX).consTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞
    (routeReaders X)) (TX).σ (fun w l => (TX).word w l) ((TX).lmatTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟
    𝐜) (routeTwist X (routeTyping X)) (routeReaders X) (HRX) (routeMLs X)) (𝐃ᵢ.locKeysR (routeRail X)) (𝐃ᵢ.turnKR
    (routeRail X)) (𝐃ᵢ.keyK (routeRail X)) (uWinLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (HX) (dX)
    routeDecProgram (𝐃ᵢ.keyK (routeRail X)))
/-- The leaf hook program of the island cores at probe tables (`EvenProg.leafHPKW`). -/
local notation "𝐋𝐅𝐇" PT₀:max => (EvenProg.leafHPKW LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (HX) (dX)
    (readerCount_le_textLabelCount (routeTDatum X)) PT₀ (textLabelCode (routeTDatum X))
    (routeReaders_le_textLabelCount X) 𝐮𝐧 𝐡𝐮𝐧 (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable)
    ((EvenProg.scalarLedgerOps Γ k).wt) ((turnCoords (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable) (letterCupOf
    (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜))))) ((TX).consTL (routeTD_laws X (routeTyping X))
    (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)) ((TX).prowTL (routeTD_laws X (routeTyping X))
    (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders X) (HRX) (routeMLs X)) (𝐃ᵢ.leafKeysR (routeRail X))
    (𝐃ᵢ.leafNVR (routeRail X)) (𝐃ᵢ.leafNWR (routeRail X)) (𝐃ᵢ.turnKR (routeRail X)) (𝐃ᵢ.leafKOR (routeRail X))
    (𝐃ᵢ.keyK (routeRail X)) (uWinLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (HX) (dX) routeDecProgram
    (𝐃ᵢ.keyK (routeRail X))))
/-- The strip values program of the island cores at probe tables (`EvenProg.stripVPKL`). -/
local notation "𝐒𝐕𝐏" PT₀:max => EvenProg.stripVPKL LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (HX) (dX)
    PT₀ (𝐃ᵢ.keyK (routeRail X)) (TX) 𝐮𝐧 𝔞 (EvenProg.slotLBits (R₀X).letters (routeReaders X)) (TX).σ 𝐃ᵢ.far 𝐃ᵢ.dualL
    (routeLetterFinProgram 𝐂₀) (EvenProg.capPortTabProgram (𝐃ᵢ.keyK (routeRail X)) (nextCapL 𝐃ᵢ.nextPort (𝐃ᵢ.keyK (routeRail X))))
    (routeLetterMapProgram 𝐂 𝐮𝐧) (slotMapProgram (EvenProg.slotLBits (R₀X).letters (routeReaders X)) (untypeLetter (routeReaders X)
    𝐮𝐧 𝐡𝐮𝐧)) (slotMapProgram (EvenProg.slotLBits (R₀X).letters (routeReaders X)) (untypeLetter (routeReaders X) 𝐮𝐧 𝐡𝐮𝐧))
    (gateTabPL PT₀ (EvenProg.scalarLedgerOps Γ k) (𝐃ᵢ.keyK (routeRail X)) (gateHL (laws := (routeTD_laws X
    (routeTyping X))) (R₀ := 𝐂₀.datum 𝐟 𝐜) (TX) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders X)
    (HRX) (routeMLs X) PT₀ 𝐃ᵢ.far 𝐃ᵢ.dualL 𝐃ᵢ.nextPort 𝐃ᵢ.gate (fun a Q => 𝐃ᵢ.gateLabelsL (act := 𝔞) (routeReaders X)
      (fun t =>
    copySlotConj_apply_one _ _ t) a Q) (𝐃ᵢ.keyK (routeRail X)) ((EvenProg.scalarLedgerOps Γ k).wt))) (idTabPL PT₀
    (EvenProg.scalarLedgerOps Γ k) (EvenProg.slotLBits (R₀X).letters (routeReaders X)) (idProbeHL (laws :=
    (routeTD_laws X (routeTyping X))) (R₀ := 𝐂₀.datum 𝐟 𝐜) (TX) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X))
    (routeReaders X) (HRX) (routeMLs X) PT₀ ((EvenProg.scalarLedgerOps Γ k).wt))) (idLTabPL PT₀
    (EvenProg.scalarLedgerOps Γ k) (𝐃ᵢ.keyK (routeRail X)) (idLHL (laws := (routeTD_laws X (routeTyping X))) (R₀ :=
    𝐂₀.datum 𝐟 𝐜) (TX) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders X) (HRX) (routeMLs X) PT₀
    (𝐃ᵢ.keyK (routeRail X)) ((EvenProg.scalarLedgerOps Γ k).wt))) (gateWBL PT₀ (EvenProg.scalarLedgerOps Γ k) (𝐃ᵢ.keyK
    (routeRail X)) (gateHL (laws := (routeTD_laws X (routeTyping X))) (R₀ := 𝐂₀.datum 𝐟 𝐜) (TX) (routeMat 𝐂₀ 𝐟 𝐜)
    (routeTwist X (routeTyping X)) (routeReaders X) (HRX) (routeMLs X) PT₀ 𝐃ᵢ.far 𝐃ᵢ.dualL 𝐃ᵢ.nextPort 𝐃ᵢ.gate (fun a
    Q => 𝐃ᵢ.gateLabelsL (act := 𝔞) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) a Q) (𝐃ᵢ.keyK (routeRail X))
    ((EvenProg.scalarLedgerOps Γ k).wt))) (idWBL PT₀ (EvenProg.scalarLedgerOps Γ k) (idProbeHL (laws := (routeTD_laws
    X (routeTyping X))) (R₀ := 𝐂₀.datum 𝐟 𝐜) (TX) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders X)
    (HRX) (routeMLs X) PT₀ ((EvenProg.scalarLedgerOps Γ k).wt))) (uWinLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl
    (𝐂₀.datum 𝐟 𝐜) (HX) (dX) routeDecProgram (𝐃ᵢ.keyK (routeRail X)))
/-- The block of the probe walk at probe tables (`EvenProg.probeBlockPL`). -/
local notation "𝐁𝐋𝐊" PT₀:max => EvenProg.probeBlockPL LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (R₀X) (HX) (dX) PT₀
    (aToksBits (routeTDatum X) (HX)) (routeLocLP (routeTable X (routeTyping X)) (routeTable X (routeTyping
    X)).islandLabel) (routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (𝐋𝐎𝐂
    PT₀) (𝐋𝐅𝐇 PT₀) (𝐒𝐕𝐏 PT₀)

set_option maxHeartbeats 1000000 in
/-- **The oracle of the base of the walk of an entry fits the expression** (Lemma 14.37): with the strip pairs of
the walk and the strip references at the strip labels of the route, at the word coordinates of the expansion over
the table of the route (`rwOracleFits_strip` at the oracle of the walk, moved to the oracle of the base below the
word nodes by `routeOracleExt_of_lt`, and `oracleFits_stripRefAt` at `routeEntry_stripRefShapes`). -/
theorem routeEntry_rootFitE {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) (x : Input D) {nz : ℕ}
    (z : Fin nz → Fin (dX)) (hd : (routeDomPAt X d Cp finite).run (x, List.ofFn z) = true) :
    OracleFits (turnCoords (XE) (letterCupOf (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)))
      (eraseDecorated (𝐏𝐟 x))) (decoAlg 𝐏𝐓 (𝐃𝐓 (List.ofFn z))) (𝐎𝐄 (List.ofFn z)) (fun g σ => StripPairW
      (eraseDecorated (𝐏𝐟 x)) (routeStripL X) g (DecoSel.den 𝐏𝐓 (𝐃𝐓 (List.ofFn z)) σ) ∧ (StripRefAt
      (eraseDecorated (𝐏𝐟 x)) 𝐏𝐓 (fun y => 𝐮𝐧 ((𝐃𝐓 (List.ofFn z)).lo y)) (routeStripL X) 𝐃ᵢ.stripOf) g σ) (𝐜𝐟 x) 0 := by
  kernel_exact_at_goal (oracleFits_stripRefAt
        (StripRefAt (eraseDecorated (𝐏𝐟 x)) 𝐏𝐓 (fun y => 𝐮𝐧 ((𝐃𝐓 (List.ofFn z)).lo y))
        (routeStripL X) 𝐃ᵢ.stripOf) (𝐜𝐟 x) 0 (oracleFits_congr (𝐜𝐟 x) 0 (fun k _ hk => ((routeOracleExt_of_lt 𝐂₀ 𝐟 𝐜
        (routeRail X) (routeTableSide X).table TT (HRX) (eraseDecorated (𝐏𝐟 x)) (𝐏𝐟 x) (𝐓𝐦𝐟 x) (fun m => (pairValue
        (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐨𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X))
        (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) m).left) (fun l => LT.leafFlagP.run l)
        (𝐜𝐟 x) (Nat.zero_add (nWord (𝐜𝐟 x)) ▸ hk)).symm : (𝐎𝐑 (List.ofFn z)) k = (𝐎𝐄 (List.ofFn z)) k))
        (rwOracleFits_strip (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (C₀ := 𝐂₀) (A := routeTwist X
           (routeTyping X)) (act := 𝔞) (readers := routeReaders X) (hreaders := 𝐡𝐫₀) (code := textLabelCode
           (routeTDatum X)) (X := XX) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount := 𝐡𝐜𝐔) (hreaders₀ := 𝐡𝐫₀) (hτ :=
           routeSlotTwistR X) (P := 𝐏𝐟 x) (c := 𝐜𝐟 x) (mk := 𝐦𝐤𝐟 x) (Tm := 𝐓𝐦𝐟 x) (Ws := 𝐖𝐬𝐟 x) (Wo := 𝐖𝐨𝐟 x) (wp :=
           𝐰𝐩𝐟 x) (D₀ := 𝐃₀𝐟 x) (stripL := routeStripL X) (hE := (routeEnv_closed X d Cp finite
           x).choose_spec.choose_spec) (hfit := by kernel_exact_at_goal (routeFam_hkind X (hT :=
                                                     ((routeFamStates_env X d Cp finite) (x)).hT)
           (hprobes := ((routeFamStates_env X d Cp finite) (x)).hprobes) (typed := ((routeFamStates_env X d Cp finite)
           (x)).typed) (hlabels := ((routeFamStates_env X d Cp finite) (x)).hlabels) (hLC := ((routeFamStates_env X d
           Cp finite) (x)).hLC) (hcaps := ((routeFamStates_env X d Cp finite) (x)).hcaps) (hcups :=
           ((routeFamStates_env X d Cp finite) (x)).hcups) (hpos := (𝐡𝐩)) (hS := ((routeFamStates_env X d Cp finite)
           (x)).hS) (TP := (fun _ => 𝐓𝐏) (x)) (hss := ((routeFamStates_env X d Cp finite) (x)).hss) (hrd :=
           ((routeFamStates_env X d Cp finite) (x)).hrd) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (hreaders₀ := 𝐡𝐫₀) (hdual := 𝐡𝐝𝐮)
           (hlo := 𝐡𝐥𝐨) (E := ⟨[], [], (routeEnv_closed X d Cp finite x).choose⟩)
           (ps := (routeEnv_closed X d Cp finite x).choose_spec.choose)
           (hE := by kernel_exact_at_goal (routeEnv_closed X d Cp finite x).choose_spec.choose_spec))) (Dom := fun
           Y => 𝐑𝐃 Y) (hQw := fun Y _ => by
             kernel_exact_at_goal (routeStrips_stripPairW_route X (hT := ((routeFamStates_env X d Cp finite) (x)).hT)
           (hprobes := ((routeFamStates_env X d Cp finite) (x)).hprobes) (typed := ((routeFamStates_env X d Cp finite)
           (x)).typed)
           (hlabels := ((routeFamStates_env X d Cp finite) (x)).hlabels) (hLC := ((routeFamStates_env X d Cp finite)
           (x)).hLC)
           (hs := ((routeFamStates_env X d Cp finite) (x)).hshp) (hcups := ((routeFamStates_env X d Cp finite)
           (x)).hcups) (hpos := (𝐡𝐩))
           (hS := ((routeFamStates_env X d Cp finite) (x)).hS) (TP := (fun _ => 𝐓𝐏) (x)) (hss := ((routeFamStates_env X
           d Cp finite) (x)).hss)
           (hrd := ((routeFamStates_env X d Cp finite) (x)).hrd) (tl := 𝐭𝐥) (hdual := 𝐡𝐝𝐮) (hD := routeFamD₀_dualStarts
           X (𝐩) (𝐡𝐩) (x) Y
           (fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf (routeLiftedU 𝐂 𝐟 𝐜
           (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) XX
           (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) Y) h).left) (𝐏𝐟 x) 𝔞
           (routeKappaL (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) XX (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x)
           (𝐏𝐟 x))) (val := fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐨𝐟 x) (liftLeaf
           (routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀) (textLabelCode (routeTDatum X)) (EvenProg.outPC (routeLiftedU 𝐂 𝐟 𝐜
           (routePerm X) 𝐂₀) XX (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) Y) m).left))) (List.ofFn z) (routeDomPAt_dom X d Cp
           finite x _ hd)))
        (routeEntry_stripRefShapes X d Cp finite x (List.ofFn z) (fun l => LT.leafFlagP.run l) (routeEnv_closed X d Cp
        finite x).choose_spec.choose_spec 𝐃ᵢ (fun l h => by rw [← coreStripL_routeCoreOf X] at h; exact h) _ (fun z l
        => (congrArg 𝐮𝐧 (routeWord_hlo X z l)).trans (𝐡𝐮𝐧𝐥𝐨 l _))))

/-- **The typed oracle of the walk of an entry is the oracle of the base below the word nodes** (Lemma 14.37;
`routeOracleExt_of_lt`). -/
theorem routeEntry_orE {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) (x : Input D) {nz : ℕ}
    (z : Fin nz → Fin (dX)) (k' : ℕ) (hk : k' < nWord (𝐜𝐟 x)) :
    (𝐎𝐑 (List.ofFn z)) k' = (𝐎𝐄 (List.ofFn z)) k' :=
  (routeOracleExt_of_lt 𝐂₀ 𝐟 𝐜 (routeRail X) (routeTableSide X).table TT (HRX) (eraseDecorated (𝐏𝐟 x)) (𝐏𝐟 x) (𝐓𝐦𝐟 x)
      (fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐨𝐟 x) (liftLeaf TT (textLabelCode
      (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) m).left) (fun l =>
      LT.leafFlagP.run l) (𝐜𝐟 x) hk).symm

/-- **An oracle agreeing with the typed oracle of the walk of an entry below the word nodes fits the expression at
the kept table** (Lemma 14.37): with the strip pairs of the walk and the strip references at the strip labels of the
island cores. The oracle of the base fits at the table of the route (`routeEntry_rootFitE`), hence so does
the oracle (`oracleFits_congr`, `routeEntry_orE`); the kept table agrees with the table of the route at the table nodes
    of
the expression, whose leaves have their output words among the words of the leaves (`RouteIslandC.keptTable_eq`), so
the oracle fits at the word coordinates of the kept table (`oracleFits_congr_tables`); the strip labels of the island
cores are those of the route (`coreStripL_routeCoreOf`). -/
theorem routeEntry_coreFit {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    {code₀' : (R₀X).Perms ↪ Fin d₀'} (O : RouteEntryLedgerOpen X d Cp finite LT.env code₀' Γ k val LT) (x : Input D)
    {nz : ℕ} (z : Fin nz → Fin (dX)) (hd : (routeDomPAt X d Cp finite).run (x, List.ofFn z) = true)
    (Oz : ℕ → (decoAlg 𝐏𝐓 (𝐃𝐓 (List.ofFn z))).Sel) (hOz : ∀ k', k' < nWord (𝐜𝐟 x) → Oz k' = (𝐎𝐑 (List.ofFn z)) k') :
    OracleFits (𝐃ᵢ.routeWP (routeRail X) (𝐏𝐟 x)) (decoAlg 𝐏𝐓 (𝐃𝐓 (List.ofFn z))) Oz (fun g σ => StripPairW
      (eraseDecorated (𝐏𝐟 x)) (routeStripL X) g (DecoSel.den 𝐏𝐓 (𝐃𝐓 (List.ofFn z)) σ) ∧ StripRefAt
      (eraseDecorated (𝐏𝐟 x)) 𝐏𝐓 (fun y => 𝐮𝐧 ((𝐃𝐓 (List.ofFn z)).lo y)) 𝐃ᵢ.stripL 𝐃ᵢ.stripOf g σ) (𝐜𝐟 x) 0 := by
  have h1 := routeEntry_rootFitE X d Cp finite LT x z hd
  have h2 := oracleFits_congr (O' := Oz) (𝐜𝐟 x) 0 (fun k' _ hk => (routeEntry_orE X d Cp finite LT x z k'
    (by omega)).symm.trans (hOz k' (by omega)).symm) h1
  have hT : (𝐜𝐟 x).TablesAll (fun l s t => 𝐃ᵢ.keptTable l (portWordAt (eraseDecorated (𝐏𝐟 x)) s)
      (portWordAt (eraseDecorated (𝐏𝐟 x)) t) = (routeTableSide X).table l (portWordAt (eraseDecorated (𝐏𝐟 x)) s)
      (portWordAt (eraseDecorated (𝐏𝐟 x)) t)) := tablesAll_imp (fun _ _ _ hl => 𝐃ᵢ.keptTable_eq hl) (𝐜𝐟 x)
    ((leafNodesAt_iff_tablesAll 𝐃ᵢ.leafL 𝐃ᵢ.Zs (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x)).1 (O.hleafNodesL x))
  have h3 := (oracleFits_congr_tables 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X)
    (routeTableSide X).table 𝐃ᵢ.keptTable (eraseDecorated (𝐏𝐟 x))
    (letterCupOf (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜))) _ Oz _ (𝐜𝐟 x) 0 hT).mpr h2
  rw [show 𝐃ᵢ.stripL = routeStripL X from coreStripL_routeCoreOf X]
  unfold RouteIslandC.routeWP EvenDatumCore.routeExpansion
  exact h3

set_option maxHeartbeats 600000 in
/-- **The hypotheses of the probe evaluator at the lifts of the walk of an entry, in the form of the island cores**
(Lemma 14.37): at every selection algebra of the lifts
and every oracle, `RouteIslandC.keptProbeHypsL_core` at the kept probe hypotheses of the probe tables of the ledger
(`hPtL`), the tops of the leaves (`routeTD_htop`), the fixed slots of the word nodes (`routeIslandC_slotsFixL`), the
consistent references (`refCons_typed`) and the duals of the gates (`hdual_of_gateLaws`), with the strip test at the
strip labels of the route (`coreStripL_routeCoreOf`). -/
theorem routeEntry_coreProbeHyps {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    {code₀' : (R₀X).Perms ↪ Fin d₀'} (O : RouteEntryLedgerOpen X d Cp finite LT.env code₀' Γ k val LT) (x : Input D)
    {nz : ℕ} (z : Fin nz → Fin (dX))
    (AL : LiftSelAlg (𝐂₀.datum 𝐟 𝐜).letters (𝐂₀.datum 𝐟 𝐜).readerCount (𝐂.datum 𝐟 𝐜).Perms
      (Equiv.Perm (ClassVariant D DL DR C)) ((routeLifted 𝐂 𝐟 𝐜 (routePerm X)).moveSel (𝐂₀.datum 𝐟 𝐜).readerCount (by
        kernel_exact 𝐡𝐫₀)))
    (Oz : ℕ → (decoAlg 𝐏𝐓 (𝐃𝐓 (List.ofFn z))).Sel) :
    ProbeHypsL (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))
        (routeReaders_le_textLabelCount X) (EvenProg.outPC (routeLifted 𝐂 𝐟 𝐜 (routePerm X)) (𝐂₀.routeExpansion 𝐟 𝐜
        (routeRail X) (routeTableSide X).table) (eraseDecorated (𝐏𝐟 x))) (eraseDecorated (𝐏𝐟 x)) (turnCoords
        (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable) (letterCupOf (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f
        := 𝐟) (conj := 𝐜))) (eraseDecorated (𝐏𝐟 x))) (decoAlg 𝐏𝐓 (𝐃𝐓 (List.ofFn z))) (routeLifted 𝐂 𝐟 𝐜 (routePerm
        X)).σ AL LT.Pt
      (isLocalC 𝐃ᵢ.closeL fun l => 𝐃ᵢ.closeL l || 𝐃ᵢ.localL l) (isStripC (routeStripL X)) (isLeafC 𝐃ᵢ.leafL)
      (localHKL (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))
          (routeReaders_le_textLabelCount X) (eraseDecorated (𝐏𝐟 x)) (turnCoords (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X)
          𝐃ᵢ.keptTable) (letterCupOf (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜))) (eraseDecorated
          (𝐏𝐟 x))) (decoAlg 𝐏𝐓 (𝐃𝐓 (List.ofFn z))) LT.Pt (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable) Oz
          (EvenProg.scalarLedgerOps Γ k).wt
        ((routeLifted 𝐂 𝐟 𝐜 (routePerm X)).consTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X
            (routeTyping X)) 𝔞 ((𝐂₀.datum 𝐟 𝐜).readerCount)) (routeLifted 𝐂 𝐟 𝐜 (routePerm X)).σ (fun w l =>
            (routeLifted 𝐂 𝐟 𝐜 (routePerm X)).word w l)
        ((routeLifted 𝐂 𝐟 𝐜 (routePerm X)).lmatTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X
            (routeTyping X)) ((𝐂₀.datum 𝐟 𝐜).readerCount) (by kernel_exact 𝐡𝐫₀) (routeMLs X)))
      (stripSHKL (textLabelCode (routeTDatum X)) 𝔞 (EvenProg.inPC (routeLifted 𝐂 𝐟 𝐜 (routePerm X)) (𝐂₀.routeExpansion
          𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable) (eraseDecorated (𝐏𝐟 x))) (EvenProg.outPC (routeLifted 𝐂 𝐟 𝐜 (routePerm X))
          (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable) (eraseDecorated (𝐏𝐟 x))) (eraseDecorated (𝐏𝐟 x))
          (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable) AL LT.Pt 𝐏𝐓 (𝐃𝐓 (List.ofFn z)) Oz (routeLifted 𝐂 𝐟 𝐜
          (routePerm X)).σ
        𝐃ᵢ.far 𝐃ᵢ.dualL (nextCapL 𝐃ᵢ.nextPort (𝐃ᵢ.keyK (routeRail X))) (fun y => 𝐮𝐧 ((𝐃𝐓 (List.ofFn z)).lo y))
        (untypeLetter ((𝐂₀.datum 𝐟 𝐜).readerCount) 𝐮𝐧 𝐡𝐮𝐧) (untypeLetter ((𝐂₀.datum 𝐟 𝐜).readerCount) 𝐮𝐧 𝐡𝐮𝐧) (refLift
            (routeLifted 𝐂 𝐟 𝐜 (routePerm X)) 𝐮𝐧 𝐏𝐓 (𝐃𝐓 (List.ofFn z)))
        (gateHL (routeLifted 𝐂 𝐟 𝐜 (routePerm X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ((𝐂₀.datum 𝐟
            𝐜).readerCount) (by kernel_exact 𝐡𝐫₀) (routeMLs X) LT.Pt 𝐃ᵢ.far 𝐃ᵢ.dualL 𝐃ᵢ.nextPort 𝐃ᵢ.gate
          (𝐃ᵢ.gateLabelsL (act := 𝔞) ((𝐂₀.datum 𝐟 𝐜).readerCount) (fun t => copySlotConj_apply_one _ _ t)) (𝐃ᵢ.keyK
            (routeRail X))
              (EvenProg.scalarLedgerOps Γ k).wt)
        (idProbeHL (routeLifted 𝐂 𝐟 𝐜 (routePerm X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ((𝐂₀.datum 𝐟
            𝐜).readerCount) (by kernel_exact 𝐡𝐫₀) (routeMLs X) LT.Pt (EvenProg.scalarLedgerOps Γ k).wt)
        (idLHL (routeLifted 𝐂 𝐟 𝐜 (routePerm X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) ((𝐂₀.datum 𝐟
            𝐜).readerCount) (by kernel_exact 𝐡𝐫₀) (routeMLs X) LT.Pt (𝐃ᵢ.keyK (routeRail X))
              (EvenProg.scalarLedgerOps Γ k).wt) (𝐃ᵢ.keyK
            (routeRail X)))
      (leafHKL (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X))
          (routeReaders_le_textLabelCount X) (eraseDecorated (𝐏𝐟 x)) (turnCoords (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X)
          𝐃ᵢ.keptTable) (letterCupOf (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜))) (eraseDecorated
          (𝐏𝐟 x))) (decoAlg 𝐏𝐓 (𝐃𝐓 (List.ofFn z))) LT.Pt (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable) Oz
          (EvenProg.scalarLedgerOps Γ k).wt
        ((routeLifted 𝐂 𝐟 𝐜 (routePerm X)).consTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X
            (routeTyping X)) 𝔞 ((𝐂₀.datum 𝐟 𝐜).readerCount)) AL
        ((routeLifted 𝐂 𝐟 𝐜 (routePerm X)).prowTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X
            (routeTyping X)) ((𝐂₀.datum 𝐟 𝐜).readerCount) (by kernel_exact 𝐡𝐫₀) (routeMLs X)) (𝐃ᵢ.turnKR (routeRail X)))
      (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable) Oz (fun c σ => (fun g σ => StripPairW (eraseDecorated (𝐏𝐟 x))
          (routeStripL X) g (DecoSel.den 𝐏𝐓 (𝐃𝐓 (List.ofFn z)) σ)) c σ ∧ StripRefAt (eraseDecorated (𝐏𝐟 x)) 𝐏𝐓 (fun y
          => 𝐮𝐧 ((𝐃𝐓 (List.ofFn z)).lo y)) 𝐃ᵢ.stripL 𝐃ᵢ.stripOf c σ)
      (𝐃ᵢ.keyK (routeRail X)) ((routeLifted 𝐂 𝐟 𝐜 (routePerm X)).consTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟
          𝐜) (routeTwist X (routeTyping X)) 𝔞 ((𝐂₀.datum 𝐟 𝐜).readerCount)) ((routeLifted 𝐂 𝐟 𝐜 (routePerm X)).outSelL
          ((𝐂₀.datum 𝐟 𝐜).readerCount) (by kernel_exact 𝐡𝐫₀) 𝐂𝐎𝐋)
      (fun w l => (routeLifted 𝐂 𝐟 𝐜 (routePerm X)).word w l) (fun tw l => (routeLifted 𝐂 𝐟 𝐜 (routePerm X)).selWord
          ((𝐂₀.datum 𝐟 𝐜).readerCount) (by kernel_exact 𝐡𝐫₀) tw l)
      ((routeLifted 𝐂 𝐟 𝐜 (routePerm X)).prowTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X
          (routeTyping X)) ((𝐂₀.datum 𝐟 𝐜).readerCount) (by kernel_exact 𝐡𝐫₀) (routeMLs X))
      ((routeLifted 𝐂 𝐟 𝐜 (routePerm X)).lmatTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X
          (routeTyping X)) ((𝐂₀.datum 𝐟 𝐜).readerCount) (by kernel_exact 𝐡𝐫₀) (routeMLs X)) :=
  𝐃ᵢ.keptProbeHypsL_core (routeRail X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X) 𝐮𝐧 𝐡𝐮𝐧 𝐏𝐓 (𝐃𝐓
            (List.ofFn z)) LT.Pt (EvenProg.scalarLedgerOps Γ k).wt O.hPtL (textLabelCode (routeTDatum X))
            (readerCount_le_textLabelCount (routeTDatum X)) (routeReaders_le_textLabelCount X) (eraseDecorated (𝐏𝐟 x))
            AL Oz (fun g σ => StripPairW (eraseDecorated (𝐏𝐟 x)) (routeStripL X) g (DecoSel.den 𝐏𝐓 (𝐃𝐓
            (List.ofFn z)) σ)) 𝐂𝐎𝐋 (routeCouponLetters X (routeTD_readerCount_pos X (routeML X))) (routeTD_htop X
            𝐃ᵢ.forced (routeReaders X) (eraseDecorated (𝐏𝐟 x))) (routeIslandC_slotsFixL X (routeML X) 𝐃ᵢ 𝐈𝐌 rfl
            (eraseDecorated (𝐏𝐟 x)) (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X)
            (readerCount_le_textLabelCount (routeTDatum X))) (routeActsOnSortsR X) (refCons_typed (TX) 𝐮𝐧
            (XX).letterOf 𝐭𝐥 (𝐏𝐟 x) (𝐃𝐓 (List.ofFn z)) (routeWord_hmate X) (routeWord_hdual X) (routeWord_hlo X)
            𝐡𝐮𝐧𝐥𝐨) (hdual_of_gateLaws (R₀ := R₀X) (D := 𝐃𝐓 (List.ofFn z)) 𝐮𝐧 (TX) 𝐃ᵢ.gateLaws 𝐡𝐮𝐧𝐥𝐨 (fun t => (routeTD X
            (routeTyping X)).lo_dual_datum (f := 𝐟) (conj := 𝐜) t.1) (fun y => routeLifted_lo_untyped (routeTD X
            (routeTyping X)) (routeDatumAt X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeNames_nodup X (routeTyping X))
            (𝐥𝐨𝐓 y))) (routeStripL X) (coreStripL_routeCoreOf X)

end Route

end SymPlGH.Record.Direct
