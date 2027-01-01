module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryOpenRoute
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryCoreFits
public import SymPlGH.Even.Direct.Route.RouteFamRootInputs
public import SymPlGH.Even.Direct.TD.TDEntryRootInOf
public import SymPlGH.Even.Direct.Route.RouteCapInputs
public import SymPlGH.Even.Direct.Typed.TypedHandleWalk
public import SymPlGH.Even.Direct.Lifted.LiftedTableLift

/-!
# The inputs of the root of the evaluator of an entry of the route at their oracle words

Lemmas 14.34, 14.36 and 14.37, at the lifts of the letters
(Section 14).

At the tables of the entries of the route on a covering ledger, at every tuple of the domain whose positions are carried
(the program `routeEntryZstarP`), the inputs of the root of the evaluator are at their oracle words (the premise
`hrootInL` of `RouteEntryGateIn`; `routeEntry_hrootInL`): `TDEntryTupleData.rootIn` at the data of the entry at the
tuple, with the labelling of the root reading the tuple and the turns of the oracle (`routeOpen_hroot`), the fit of the
oracle at the root (`oracleFits_stripRefAt`), the flow of the tables at the lifts (`tableFlowL_liftTabF`), the read caps
and the transports read at the typed letters of their input words (`capTurns_or_nil_of_off`, `capOracle_letters`,
`trOracle_letters`), and the empty input of the root compatible with the strands and at the decorated input words of
the transports (`routeFam_rootInputs`), the turns of the oracle of the walk being those of the oracle of the base at the
offsets of the word nodes (`oracleTurns_congr`, `routeOracleExt_of_lt`).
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

attribute [local instance] Classical.propDecidable routeLabelsFintype

attribute [local irreducible] CExpr.AddrsIn CExpr.PortsMoved finalKt cutReadsOf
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

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K]
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
  (Ct : FramedCyclicPresentation D period) (rawt : Ct.HasFiniteRawType) (ET : RouteEnvTables X) {d₀' : ℕ}
  (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')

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
/-- The untyped selected letter of a typed selected letter of the route. -/
local notation "𝐔𝐋" => untypeLetter (R := routeTDatum X) (R₀ := R₀X) (routeReaders X) 𝐮𝐧 𝐡𝐮𝐧

/-- The strip values program of the island cores at probe tables (`EvenProg.stripVPKL`). -/
local notation "𝐒𝐕𝐏" PT₀:max => EvenProg.stripVPKL LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (𝐂₀.datum 𝐟 𝐜) (HX) (dX)
    PT₀ (𝐃ᵢ.keyK (routeRail X)) (TX) 𝐮𝐧 𝔞 (EvenProg.slotLBits (R₀X).letters (routeReaders X)) (TX).σ 𝐃ᵢ.far 𝐃ᵢ.dualL
    (routeLetterFinProgram 𝐂₀) (EvenProg.capPortTabProgram (𝐃ᵢ.keyK (routeRail X)) (nextCapL 𝐃ᵢ.nextPort (𝐃ᵢ.keyK (routeRail X))))
    (routeLetterMapProgram 𝐂 𝐮𝐧) (slotMapProgram (EvenProg.slotLBits (R₀X).letters (routeReaders X)) (𝐔𝐋))
    (slotMapProgram (EvenProg.slotLBits (R₀X).letters (routeReaders X)) (𝐔𝐋))
    (gateTabPL PT₀ (EvenProg.scalarLedgerOps Γ k) (𝐃ᵢ.keyK (routeRail X)) (gateHL (laws := (routeTD_laws X
    (routeTyping X))) (R₀ := 𝐂₀.datum 𝐟 𝐜) (TX) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders X)
    (HRX) (routeMLs X) PT₀ 𝐃ᵢ.far 𝐃ᵢ.dualL 𝐃ᵢ.nextPort 𝐃ᵢ.gate
    (fun a Q => 𝐃ᵢ.gateLabelsL (act := 𝔞) (routeReaders X) (fun t =>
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
/-- **The inputs of the root of the evaluator of an entry of the route are at their oracle words where the positions
are carried** (Lemmas 14.34, 14.36 and 14.37; the premise `hrootInL` of `RouteEntryGateIn`): at a tuple of the
domain accepted by the program of the carried positions (`hgate`: there the carried positions of the compiled state
of the decorated replay hold, `RouteFamCarried`), with the premises of the flows of the owners of the replay
(`hown`, `RouteFamOwnersOpen`), `TDEntryTupleData.rootIn` at the data of the entry at the tuple: the labelling of
the root reading the tuple and the turns of the oracle (`routeOpen_hroot`, its turns moved to the oracle of the base
by `oracleTurns_congr`), the fit of the oracle at the root (`oracleFits_stripRefAt`), the flow of the tables at the
lifts (`tableFlowL_liftTabF`, the tables untwisted and forced at their typed images), the read caps off the rails
reading slots or closing the empty word and read at the typed letters of their input words, as the transports
(`capTurns_or_nil_of_off`, `capOracle_letters`, `trOracle_letters` under the condition of the walk at the blocks),
and the empty input of the root compatible with the strands and at the decorated input words of the transports
(`routeFam_rootInputs`). -/
theorem routeEntry_hrootInL (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
    (offZ : ∀ (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ}, CExpr.expandVars (XX) (WSOF x) (COF x)
      = some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin (dX), (routeDomPAt X d Cp finite).run (x, List.ofFn z) =
      true → (routeEntryZstarP X d Cp finite ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env).run
      (x, List.ofFn z) = false → ∑ ℓ, (if Agrees (textLabelCode (routeTDatum X))
      (routeReaders_le_textLabelCount X) E ℓ ps (List.ofFn z) then RECOF E ℓ else 0) = 0)
    (hown : RouteFamOwnersOpen X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
      (routeEnvS X d Cp finite)
      (readerCount_le_textLabelCount (routeTDatum X)) (routeML X) (fun _ => routeExtraction X))
    (hgate : ∀ (x : Input D) (Y : List (Fin (dX))), 𝐑𝐃 Y →
      (routeEntryZstarP X d Cp finite ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env).run (x, Y) =
        true → RouteFamCarried X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
      (routeEnvS X d Cp finite) x Y) :
    PiDom (routeEntryLedgerRest X d Cp finite Ct rawt ET code₀' Γ k val hval offZ) := by
  intro x E ps hE z hd hz
  let LT : RouteEntryLedgerTables X Γ k val := (routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval
  have hY := routeDomPAt_dom X d Cp finite x _ hd
  -- the labelling of the root reading the tuple and the turns of the oracle
  have H := (routeOpen_hroot X (st := (fun x => respellState ((routeDesignAt X d
      Cp finite).replay.run x).1)) (p := (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)) (hpos :=
      routeReaders_pos X (routeML X)) (TP := fun _ => letterSrcTablePieces (transportLabel := (routeTable X
      (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (ss := routeEnvSs X d Cp finite) (rd :=
      routeEnvRd X d Cp finite) (S := routeEnvS X d Cp finite) (hrd := readerCount_le_textLabelCount
      (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X) (M := routeML X) (carries := routeCarry X)
      (e₀f := fun x => (routeEnv_closed X d Cp finite x).choose) (psf := fun x => (routeEnv_closed X d Cp
      finite x).choose_spec.choose) (hEf := fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec) (hcount := (routeTD_readerCount_pos X (routeML X))) (hst :=
      routeFamStates_env X d Cp finite) (hc := routeEnv_hc X d Cp finite) (htm := routeWitnessOpen_htm X (fun
      x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ =>
      letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel) (coreOf :=
      routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeTableSide
      X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
      (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x =>
      (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X d Cp finite
      x).choose_spec.choose_spec)) (hsplit := routeWitnessOpen_hsplit X (fun x => ((routeDesignAt X d Cp
      finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel
      := (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X))
      (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite)
      (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite)) (hlifts :=
      routeWitnessOpen_hlifts X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X
      (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
      X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
      (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (fun x => (routeEnv_closed X d Cp finite
      x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose) (fun x => (routeEnv_closed X
      d Cp finite x).choose_spec.choose_spec)) (Xf := fun _ => routeExtraction X) (hshapes := route_shapes_at X
      d Cp finite) (hcapR := fun ξ _ _ r _ => routeCapsRead X ((routeDesignAt X d Cp finite).replay.run ξ).1
      r) (hTin := fun ξ => routeInputUnitG X _ (routeFinal_terminal X d Cp finite ξ) (routeFinal_probes X d Cp
      finite ξ) (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d Cp finite ξ)
      (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc) (hfree := fun {_} hT typed {_} hv
      {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr) (tp := stateTpT (routeTD X (routeTyping X))
      (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X
      (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X)
      (routeM₀ X)) (Q := RouteTransportQ X) (natural := natural_stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X
      (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M =>
      routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
      (routeTyping X)) (routeM₀_mem X) x hx M))) x (List.ofFn z) (routeDomPAt_dom X d Cp finite x _ hd)
  refine H.elim fun e₀ H => H.elim fun ps' H => H.elim fun he₀ H => H.elim fun ℓ H => ?_
  have h₁ := H.1
  have h₂ := H.2.1
  have h₃ := H.2.2
  have h := hE.symm.trans ((routeEnv_hexp X d Cp finite x).trans he₀)
  injection h with h
  injection h with h hp
  injection h with _ h
  injection h with _ h
  subst hp
  subst h
  have hOE : ∀ k, 0 ≤ k → k < 0 + nWord (𝐜𝐟 x) → (𝐎𝐑 (List.ofFn z)) k = (𝐎𝐄 (List.ofFn z)) k :=
    fun k _ hk => by kernel_exact_at_goal (routeOracleExt_of_lt 𝐂₀ 𝐟 𝐜 (routeRail X) (routeTableSide X).table TT
      (HRX) (eraseDecorated (𝐏𝐟 x)) (𝐏𝐟 x) (𝐓𝐦𝐟 x) (fun m => (pairValue (routeSlotTwistR X).act
      (routeSlotTwistR X).mul (𝐖𝐨𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE
      (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) m).left) (fun l => LT.leafFlagP.run l) (𝐜𝐟 x)
      (lt_of_lt_of_eq hk (Nat.zero_add _))).symm
  erw [oracleTurns_congr (𝐜𝐟 x) 0 hOE] at h₃
  -- the fit of the oracle at the root
  have hfit := routeEntry_rootFitE X d Cp finite LT x z hd
  -- the empty input of the root: compatible with the strands and at the decorated input words of the transports
  obtain ⟨hA, hB⟩ := routeFam_rootInputs X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
      (routeEnvS X d Cp finite)
    (readerCount_le_textLabelCount (routeTDatum X)) (routeML X) (routeFamStates_env X d Cp finite)
    (fun x => (routeEnv_closed X d Cp finite x).choose) (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose)
    (fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)
    (fun ξ => routeFam_hkind X (hT := ((routeFamStates_env X d Cp finite) ξ).hT)
      (hprobes := ((routeFamStates_env X d Cp finite) ξ).hprobes)
      (typed := ((routeFamStates_env X d Cp finite) ξ).typed)
      (hlabels := ((routeFamStates_env X d Cp finite) ξ).hlabels) (hLC := ((routeFamStates_env X d Cp finite) ξ).hLC)
      (hcaps := ((routeFamStates_env X d Cp finite) ξ).hcaps) (hcups := ((routeFamStates_env X d Cp finite) ξ).hcups)
      (hpos := (𝐡𝐩)) (hS := ((routeFamStates_env X d Cp finite) ξ).hS) (TP := 𝐓𝐏)
      (hss := ((routeFamStates_env X d Cp finite) ξ).hss) (hrd := ((routeFamStates_env X d Cp finite) ξ).hrd)
      (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (hreaders₀ := 𝐡𝐫₀) (hdual := 𝐡𝐝𝐮) (hlo := 𝐡𝐥𝐨)
      (hE := (routeEnv_closed X d Cp finite ξ).choose_spec.choose_spec))
    (fun ξ Y _ => routeStrips_stripPairW_route X (hT := ((routeFamStates_env X d Cp finite) ξ).hT)
      (hprobes := ((routeFamStates_env X d Cp finite) ξ).hprobes)
      (typed := ((routeFamStates_env X d Cp finite) ξ).typed)
      (hlabels := ((routeFamStates_env X d Cp finite) ξ).hlabels) (hLC := ((routeFamStates_env X d Cp finite) ξ).hLC)
      (hs := ((routeFamStates_env X d Cp finite) ξ).hshp) (hcups := ((routeFamStates_env X d Cp finite) ξ).hcups)
      (hpos := (𝐡𝐩)) (hS := ((routeFamStates_env X d Cp finite) ξ).hS) (TP := 𝐓𝐏)
      (hss := ((routeFamStates_env X d Cp finite) ξ).hss) (hrd := ((routeFamStates_env X d Cp finite) ξ).hrd)
      (tl := 𝐭𝐥) (hdual := 𝐡𝐝𝐮) (hD := routeFamD₀_dualStarts X (𝐩) (𝐡𝐩) ξ Y _ _ _ _) (val := _))
    (fun _ => routeExtraction X) (route_shapes_at X d Cp finite)
    (fun ξ _ _ r _ => routeCapsRead X ((routeDesignAt X d Cp finite).replay.run ξ).1 r)
    (fun ξ => routeInputUnitG X _ (routeFinal_terminal X d Cp finite ξ) (routeFinal_probes X d Cp finite ξ)
      (routeFinal_typed X d Cp finite ξ) (routeFinal_ownerLabels X d Cp finite ξ)
      (routeFinal_labelComponents X d Cp finite ξ))
    (fun ρ k' g tu htu => letters_couponOutLOf _ _ _ _ _ _ _
      (routeUntyped_lo X (routeTyping X) 𝐟 𝐜 (routePerm X))
      (typedCouponOut_letters (routeTD X (routeTyping X)) 𝐟 𝐜 (routeWalk_readerPos X (routeML X))) ρ k' g tu htu)
    hown x (List.ofFn z) hY (hgate x _ hY hz)
  -- the turn tuple of the oracle of the base at the root is the turn tuple of the walk
  have ht := oracleTurns_congr (A := decoAlg 𝐏𝐓 (𝐃𝐓 (List.ofFn z)))
    (hr := readerCount_le_textLabelCount (routeTDatum X))
    (𝐜𝐟 x) 0 (fun k _ hk => ((routeOracleExt_of_lt 𝐂₀ 𝐟 𝐜 (routeRail X) (routeTableSide X).table TT (HRX)
      (eraseDecorated (𝐏𝐟 x)) (𝐏𝐟 x) (𝐓𝐦𝐟 x) (fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul
      (𝐖𝐨𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x)
      (List.ofFn z)) m).left) (fun l => LT.leafFlagP.run l) (𝐜𝐟 x) (Nat.zero_add (nWord (𝐜𝐟 x)) ▸ hk)) :
        (𝐎𝐄 (List.ofFn z)) k = (𝐎𝐑 (List.ofFn z)) k))
  exact TDEntryTupleData.rootIn _ (by kernel_exact (routeEnv_hexp X d Cp finite x).symm.trans hE) ℓ h₁ h₂ hfit h₃
    (tableFlowL_liftTabF (routeTL X) (routeWalkImage X) (routeTD_laws X (routeTyping X)) 𝐡𝐫₀
      (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping X)).one 𝔞 (fun g => copySlotConj_one _ _ g)
      (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X) (readerCount_le_textLabelCount (routeTDatum X))
      (routeEx X) (eraseDecorated (𝐏𝐟 x))
      (routeCouponOutL X (routeWalkImage X) (routeWalk_readerPos X (routeML X)) 𝐮𝐧 (routeWalk_hun X))
      (routeTableSide_untwisted X)
      (fun l u v e he ρ hU => LiftedLetters.forcedR_typedImage (routeWalkImage X) (routeTD_laws X (routeTyping X))
        (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping X)).one ρ e hU (𝐃ᵢ.forced l u v e he)))
    (fun q _ _ ρ hQb {_E} {_ps} hq => capOracle_letters (routeWord_hlo X) (routeWord_hmate X) (routeWord_hdual X) rfl
      (hQb.2.2 q rfl (railWord_eq_false_of_off (hQb.2.1 q rfl))) hq)
    (fun q _ _ _ hQb => by
      kernel_exact (capTurns_or_nil_of_off (R := R₀X) (X := XX)
        (letterCupOf (R := R₀X) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)))
        (letterCap := letterCapOf (R := R₀X) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)))
        (rail := routeRail X) (fun _ => rfl)
        (readSlots_letterCapOf (R := R₀X) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)))
        (eraseDecorated (𝐏𝐟 x)) q (hQb.2.1 q rfl)))
    (fun l s t _ _ _ hQb hl {_E} {_ps} hq => trOracle_letters (routeWord_hlo X) rfl
      ((hQb.1.1.2 (by trivial) (fun _ h => by cases h)).2) hl hq)
    (fun _ _ _ _ _ h => h) ht hA hB

end Route

end SymPlGH.Record.Direct
