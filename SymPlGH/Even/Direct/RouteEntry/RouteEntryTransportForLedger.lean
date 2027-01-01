module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTransportOnCodes
public import SymPlGH.Even.Direct.Route.RouteTrVisitOutputs
public import SymPlGH.Even.Direct.Route.RouteTrVisitPremises
public import SymPlGH.Even.Direct.Route.RouteIslandZHyps
public import SymPlGH.Even.Direct.RouteEntry.Notation
/-!
# The bent strip of a transport visit at the ledger of an entry of the route

See Lemmas 14.36 and 14.37.

At a transport visit of the walk of the route, the premises of the visit give the facts of its tuples
(`RouteTrVisitPremises.facts`); with the environment of the entry at the codes of the tuples
(`routeEntry_transportOnCodes`) and the ledger facts of the entry (`routeEntry_transportLedger`) they give the good
rows of the bent strip and the representation of its reached columns (`routeEntry_transportForLedger`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 50000
set_option linter.unusedSectionVars false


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

local notation "𝐈𝐄" Y:max => routeBaseIr X (𝐏𝐟 x) (𝐜𝐟 x) (routeFamInputMerged X (𝐩 x) 𝐡𝐩 (𝐂𝐑 x) (routeEnvS X d Cp
    finite x)) Y

variable {ET : RouteEnvTables X} {d₀' : ℕ} {code₀' : (R₀X).Perms ↪ Fin d₀'} {Γ : Type} [CommGroup Γ]
  [Fintype (CommGroup.torsion Γ)] {k : ℕ} {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ}
  {LT : RouteEntryLedgerTables X Γ k val} (O : RouteEntryLedgerOpen X d Cp finite ET code₀' Γ k val LT)
  (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (XX) (WSOF x) (COF x) = some (⟨[], [], E⟩, ps))
  (z : Fin ps.length → Fin (dX)) (hd : (routeDomPAt X d Cp finite).run (x, List.ofFn z) = true)

open SymPlGH.Evaluation.Odd.Record.EvenProg
open SymPlGH.Record.Direct.CompileProg (lensOf)

local notation "TTp" => typedDecoProgram (TX) (XX).letterOf 𝐭𝐥 (𝐏𝐟 x)
local notation "𝐑" => routeTyping X
local notation "𝐇" => routeCouponsAt X (routeTyping X)
local notation "𝛋" => routeKeyData X (routeTyping X)
local notation "LBℓ" => EvenProg.scalarLedgerOps Γ k
local notation "TDt" => routeTD X 𝐑
open scoped Notation.sT
set_option hygiene false in
local notation "tcT" => routeTypedCouponsOf X 𝐑
open scoped Notation.curT_m0T
set_option hygiene false in
local notation "csT" => routeCur_perm X 𝐑
set_option hygiene false in
local notation "ctT" => routeCur_tr X 𝐑
open scoped Notation.hmT_mtT
local notation "𝔎ₘ" => routeLoopCaps (routeTD X (routeTyping X)) (routeDatumAt X (routeTyping X)) (rangeSection
  (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (routeTD_laws X (routeTyping X)) (routeTwist X
  (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeTwist_laws X (routeTyping X)).one
  (routeDatum_rangeSection X (routeTyping X)) (routeTD_rangeSection X (routeTyping X))

local notation "qL" => (routeTDatum X).slotWidth
local notation "𝒵" => Fin N → Fin qL
local notation "eL" z:max => (EvenProg.envLP LT.Tb LBℓ LT.Gl (TX) (XE)
  (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X))
  𝔞 code₀').run ((routeEnvIn X d Cp finite LT.env).run (x, List.ofFn (codes z)))
local notation "𝒲" => routeTW (C₀ := 𝐂₀) 𝐂 (routePerm X) 𝐟 𝐜 ws V.a V.ρ
local notation "𝒮ᵤ" => (fun z => (TX).selWord (routeReaders X) (HRX) (V.tu z)
  (leftLift (TX).σ ((portWordAt ws V.a).map 𝐂₀.lo) V.ρ))
local notation "𝒮ᵥ" => (fun z => (TX).selWord (routeReaders X) (HRX) (V.tw z)
  (leftLift (TX).σ ((portWordAt ws V.b).map 𝐂₀.lo) V.ρ))
local notation "CLℓ" => RecordCodeLegs.ofSlots (routeTDatum X) (le_refl _) (routeTD_laws X 𝐑)
local notation "hrℓ" => routeReaders_le_textLabelCount X

include O hE in
/-- **The rows and the representation of the bent strip of a transport visit at the ledger of an entry**
(Lemmas 14.36 and 14.37): the visit premises, with their oracles those of the walk at the codes of the tuples,
give the good rows of the strip and the representation of every reached column at every tuple of the domain, with
the environment and the ledger facts of the entry. -/
theorem routeEntry_transportForLedger
    {N : ℕ} {Dz : (𝒵) → Prop} {op : Fin qL → Fin qL → Fin qL → Fin qL}
    (hmal : IsMalTsev op) (hD : PreservesRelation op Dz)
    {z₀ : 𝒵} (hz₀ : Dz z₀)
    {codes : (𝒵) → Fin ps.length → Fin (dX)}
    (hd : ∀ z, Dz z → (routeDomPAt X d Cp finite).run (x, List.ofFn (codes z)) = true)
    {ws : WordProgram} {wp : CExpr (R₀X).signature → List ℕ}
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (XE)
        (letterCupOf (R := R₀X) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜))) ws c)
    {fr : (𝒵) → WFrame (LiftSt (HX) (routeTDatum X).Perms) (List (Tok (routeTDatum X) × ((HX) × (HX))))}
    {lift : HX}
    (V : RouteTrVisitPremises X 𝐈𝐌 (routeTwist X 𝐑) 𝔞 (routeReaders X) (HRX) 𝐮𝐧 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X)
        (routeReaders_pos X (routeML X)) (R₀X).signature (readerCount_le_textLabelCount (routeTDatum X))
        hrℓ (textLabelCode (routeTDatum X)) 𝐊𝐂𝐎 𝐂𝐎𝐋 (𝐏𝐟 x) ws wp (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜))
        Dz z₀ op (le_refl _) (fun z => 𝐃𝐓 (List.ofFn (codes z))) fr lift)
    (hVO : V.Or = fun z => 𝐎𝐄 (List.ofFn (codes z)))
    (hVI : V.Ir = fun z => 𝐈𝐄 (List.ofFn (codes z)))
    (ent' : Fin (routeML X).blocks → (𝒵) → LT.Pt.Entry)
    (hent : ∀ col z, Dz z → ent' col z = (tbStripEntryP LT.Tb LBℓ LT.Gl (dX) LT.Pt LT.clP LT.trProgram
      (routeGateEPT X LBℓ LT.Pt) (routeIdEPT X LBℓ LT.Pt) O.s₀ (routeGateWBT X LBℓ LT.Pt)
      (routeIdWBT X LBℓ LT.Pt) col).run
      ((wBridgeProgram LT.Tb LBℓ LT.Gl (R₀X) (dX) (wTrTokProgram LT.Tb LBℓ LT.Gl (R₀X) (dX)
        (routeTable X 𝐑).transportLabel)).run (eL z, fr z))) :
    (∃ xr, TrRowsGood TDt 𝐟 𝐜 sT (routeTD_laws X 𝐑) CLℓ (routeDatumAt X 𝐑) (routeTwist X 𝐑) 𝔞 (routeReaders X) (HRX)
      (textLabelCode (routeTDatum X)) hrℓ 𝔎ₘ
      (routeMLs X) LT.Pt Dz op lift (fun c => (routeLifted TDt 𝐟 𝐜 sT).Reached (routeML X) lift c) ent' xr) ∧
    ∃ hF : Forced (routeTDatum X) (routeTD_laws X 𝐑)
        (routeStripNest TDt 𝐇 sT tcT 𝐟 𝐜 csT ctT hmT mtT (𝒲).dropLast (lastCur 𝒲)),
    ∀ col z, Dz z → (routeLifted TDt 𝐟 𝐜 sT).Reached (routeML X) lift col →
      LT.Pt.Represents (ent' col z)
        (transportStripRow (lo := stateLoT TDt sT) (cl := stateCl TDt sT curT m0T) (tr := stateTrT 𝛋 sT curT m0T)
          (tp := stateTpT TDt 𝐇 sT tcT 𝐟 𝐜 curT m0T) (tin := stateTpT_input TDt 𝐇 sT tcT 𝐟 𝐜 csT hmT)
          (tout := stateTpT_output TDt 𝐇 sT tcT 𝐟 𝐜 csT ctT hmT) (cupG := stateCupG TDt sT 𝐟 𝐜 mtT) (routeMLs X)
          (TDt).lo (𝒲).dropLast (lastCur 𝒲) (routeStripLab TDt 𝐇 sT tcT 𝐟 𝐜 csT ctT hmT mtT _ _ hF) 𝒮ᵤ 𝒮ᵥ col z) := by

  obtain ⟨F, hFO, hFI, hw, hsel⟩ := V.facts (routeZ_hI X 𝐑)
    (routeTwist_laws X 𝐑).one (fun g => copySlotConj_one _ _ g) (copySlotConj_mul _ _) 𝐡𝐥𝐨 hwp
    (routeTableSide_untwisted X) hz₀
  have hOr := hFO.trans hVO
  have hIr := hFI.trans hVI
  have Led := routeEntry_transportLedger X d Cp finite O x
  obtain ⟨vals, Ks, Env⟩ := routeEntry_transportOnCodes X d Cp finite O x hE Dz codes hd
  exact F.forRoute (X := X) (I := 𝐈𝐌) (hI := routeZ_hI X 𝐑) (CL := CLℓ) (K := 𝔎ₘ)
    (readers := routeReaders X) (hreaders := HRX) (hr := hrℓ) (code := textLabelCode (routeTDatum X))
    (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (hunlo := 𝐡𝐮𝐧𝐥𝐨) (e := fun z => eL z)
    (act := 𝔞) (A := routeTwist X 𝐑) (P := LT.Pt) (ET := LT.Tb) (LB := LBℓ) (Gl := LT.Gl)
    (clP := LT.clP) (trProgram := LT.trProgram) (gateEP := routeGateEPT X LBℓ LT.Pt) (idEP := routeIdEPT X LBℓ LT.Pt)
    (s₀ := O.s₀) (WG := routeGateWBT X LBℓ LT.Pt) (WI := routeIdWBT X LBℓ LT.Pt)
    (lens := fun _ => lensOf TTp) (vals := vals) (Ks := Ks)
    (hctx := fun z hz => (Env z hz).1) (hFits := fun z hz => (Env z hz).2.1)
    (hsl := fun z hz => (Env z hz).2.2.1) (hks := fun z hz => (Env z hz).2.2.2.1)
    (hrl := fun z hz => (Env z hz).2.2.2.2.1) (hnodes := fun z hz => (Env z hz).2.2.2.2.2.1)
    (hturns := fun z hz => by rw [hOr]; with_reducible exact (Env z hz).2.2.2.2.2.2.1 _)
    (hinputs := fun z hz => by rw [hIr]; with_reducible exact (Env z hz).2.2.2.2.2.2.2.1 _)
    (hOr := fun z hz => by rw [hOr]; with_reducible exact (Env z hz).2.2.2.2.2.2.2.2 _)
    (hcovG := Led.1) (hcovI := Led.2.1) (hprowB := Led.2.2.1) (hG := Led.2.2.2.1) (hlast := Led.2.2.2.2.1)
    (hcl := Led.2.2.2.2.2.1) (hcl0 := Led.2.2.2.2.2.2.1) (htrP := Led.2.2.2.2.2.2.2.1)
    (hgate := Led.2.2.2.2.2.2.2.2.1) (hid := Led.2.2.2.2.2.2.2.2.2.1) (hGw := Led.2.2.2.2.2.2.2.2.2.2.1)
    (hIw := Led.2.2.2.2.2.2.2.2.2.2.2)
    (hA := routeTwist_laws X 𝐑) (hact1 := fun g => copySlotConj_one _ _ g) (hmal := hmal)
    (hCL := rfl) (hD := hD) (hmul := copySlotConj_mul _ _)
    (ent' := ent') (hent := hent)
    (W := 𝒲) (hw := hw) (su := 𝒮ᵤ) (sv := 𝒮ᵥ) (φ := id) (hsel := hsel)

end Route
end SymPlGH.Record.Direct
