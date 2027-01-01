module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryLedgerDefs
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupleOpenData
public import SymPlGH.Even.Direct.Route.RouteHandleShapeWK

/-!
# The premises of an entry of the route on a covering ledger

Lemma 14.37: the structure `RouteEntryLedgerOpen`.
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


attribute [local irreducible] routeFamPf routeFamCf CExpr.AddrsIn CExpr.PortsMoved respellState finalKt cutReadsOf
  CutReads.build KeyRuns.slpChains
  SymPlGH.Complexity.Structured.Program.restrictInput SymPlGH.Record.fieldedCheckerboardReplayProgram


attribute [local instance] routeLabelsFintype
attribute [local irreducible] Forced

set_option genInjectivity false

set_option genSizeOfSpec false


/-- The block program of the probe tables of the ledger tables `LT`. -/
local notation "𝐁𝐊" => routeEntryBlkPL X d Cp finite LT


/-- The column program of the island evaluation at the ledger tables `LT`. -/
local notation "𝐈𝐂" => routeEntryIslColTD X d Cp finite LT code₀'



/-- The environment of the walk at a tuple of an entry of the route on a ledger: the run of the environment program
at the lifts on the expression, the program, the tuple and the base of the environment of the entry. -/
def routeEntryEnvL {d₀' : ℕ} (code₀' : (R₀X).Perms ↪ Fin d₀') {Γ : Type} [CommGroup Γ]
    [Fintype (CommGroup.torsion Γ)] {k : ℕ} {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ}
    (LT : RouteEntryLedgerTables X Γ k val) (x : Input D) (y : List (Fin (dX))) :
    WEnvL LT.Tb LT.Gl (R₀X) (HX) (dX) :=
  (EvenProg.envLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (TX) (datumExpansionAt (routeDatumAt X
    (routeTyping X)).lo (routeDatumAt X (routeTyping X)).lo_dual_datum (routeRail X) (routeTableSide X).table)
    ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X)) 𝔞
    code₀').run (((𝐜𝐟 x, 𝐏𝐟 x), y), ((routeEnvIn X d Cp finite LT.env).run (x, y)).2)

/-- The environment of the walk at a tuple of an entry of the route is the run of the environment program. -/
theorem routeEntryEnvL_unfold {d₀' : ℕ} (code₀' : (R₀X).Perms ↪ Fin d₀') {Γ : Type} [CommGroup Γ]
    [Fintype (CommGroup.torsion Γ)] {k : ℕ} {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ}
    (LT : RouteEntryLedgerTables X Γ k val) (x : Input D) (y : List (Fin (dX))) :
    routeEntryEnvL X d Cp finite code₀' LT x y =
      (EvenProg.envLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (TX) (datumExpansionAt (routeDatumAt X
        (routeTyping X)).lo (routeDatumAt X (routeTyping X)).lo_dual_datum (routeRail X) (routeTableSide X).table)
        ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X))
        𝔞 code₀').run (((𝐜𝐟 x, 𝐏𝐟 x), y), ((routeEnvIn X d Cp finite LT.env).run (x, y)).2) :=
  rfl

attribute [local irreducible] routeEntryEnvL

/-- The base of the environment of the walk at a tuple of an entry of the route is the base of the entry. -/
theorem routeEntryEnvL_base {d₀' : ℕ} (code₀' : (R₀X).Perms ↪ Fin d₀') {Γ : Type} [CommGroup Γ]
    [Fintype (CommGroup.torsion Γ)] {k : ℕ} {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ}
    (LT : RouteEntryLedgerTables X Γ k val) (x : Input D) (y : List (Fin (dX))) :
    (routeEntryEnvL X d Cp finite code₀' LT x y).2.2 = ((routeEnvIn X d Cp finite LT.env).run (x, y)).2 :=
  congrArg (fun e => e.2.2) ((routeEntryEnvL_unfold X d Cp finite code₀' LT x y).trans (EvenProg.envLP_run ..))

/-- **The oracle table of the environment of the walk at a tuple of an entry of the route holds the oracle of the
base of the walk** (`routeEntry_hor`), at every offset. -/
theorem routeEntryEnvL_turns {d₀' : ℕ} (code₀' : (R₀X).Perms ↪ Fin d₀') {Γ : Type} [CommGroup Γ]
    [Fintype (CommGroup.torsion Γ)] {k : ℕ} {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ}
    (LT : RouteEntryLedgerTables X Γ k val) (hleafFL : ∀ l, LT.leafFlagP.run l = leafOfCore (routeCoreOf
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) l) (x : Input D)
    (y : List (Fin (dX))) (off : ℕ) :
    EvenProg.otAt (routeEntryEnvL X d Cp finite code₀' LT x y).2.2.2.2.1 off = ((𝐎𝐄 y) off).tokens := by
  obtain ⟨_, _, hE₀⟩ := routeEnv_closed X d Cp finite x
  rw [routeEntryEnvL_base]
  exact routeEntry_hor X d Cp finite LT.env hleafFL x y hE₀ off

/-- The facts of the environment of the walk at a tuple of an entry of the route on a ledger (`routeEntryEnvFacts`
at `routeEntryEnvL`). -/
def routeEntryEnvFactsL {d₀' : ℕ} (code₀' : (R₀X).Perms ↪ Fin d₀') {Γ : Type} [CommGroup Γ]
    [Fintype (CommGroup.torsion Γ)] {k : ℕ} {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ}
    (LT : RouteEntryLedgerTables X Γ k val) (hloP : ∀ a, LT.loProgram.run a = (routeEx X).letterOf a) (hKs : 1 ≤ LT.Ks)
    (x : Input D) (y : List (Fin (dX))) :=
    tdEnvFacts_of_envBase (Tb := LT.Tb) (LB := EvenProg.scalarLedgerOps Γ k) (Gl := LT.Gl) (R₀ := R₀X) (H := HX) (d :=
    dX) (T := TX) (un := 𝐮𝐧) (X := XE) (letterP := (routeNTPrograms X).readLetter) (letter_run := readLetter_run_route
    X (routeNTPrograms X)) (code := textLabelCode (routeTDatum X)) (code₀ := code₀') (act := 𝔞) (tl := 𝐭𝐥) (loT :=
    𝐥𝐨𝐓) (D₀ := 𝐃₀𝐟 x y) (hcount := 𝐡𝐜𝐔) (vz := fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul
    (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) y)
    h).left) (κ := routeKappaL TT XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x)) (hmate := routeWord_hmate
    X) (hdual := routeWord_hdual X) (hlo := routeWord_hlo X) (hunlo := 𝐡𝐮𝐧𝐥𝐨) (P₀ := 𝐏𝐟 x) (c := 𝐜𝐟 x) (y := y) (b :=
    ((routeEnvIn X d Cp finite LT.env).run (x, y)).2) (he := (routeEntryEnvL_unfold X d Cp finite code₀' LT x y).symm)
    (Ks := LT.env.Ks) (y' := []) (c' := LT.env.c₀) (EB := by kernel_exact (routeEntry_envBase X d Cp
    finite LT.env hloP hKs x y))

/-- The tokens of the environment of the walk at a tuple of an entry of the route are those of the expression. -/
theorem routeEntryEnvL_tokens {d₀' : ℕ} (code₀' : (R₀X).Perms ↪ Fin d₀') {Γ : Type} [CommGroup Γ]
    [Fintype (CommGroup.torsion Γ)] {k : ℕ} {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ}
    (LT : RouteEntryLedgerTables X Γ k val) (x : Input D) (y : List (Fin (dX))) :
    (routeEntryEnvL X d Cp finite code₀' LT x y).1.1.1 = (𝐜𝐟 x).tokens :=
  congrArg (fun e => e.1.1.1) ((routeEntryEnvL_unfold X d Cp finite code₀' LT x y).trans (EvenProg.envLP_run ..))

/-- An equation of runs transported along equal programs, inputs and values: the kernel compares the programs, the
inputs and the values as terms and never unfolds the run of a program. -/
theorem routeRun_eq_of {I O : Type} {ei : BitEncoding I} {eo : BitEncoding O} {P P' : Program I O ei eo} {x x' : I}
    {r r' : O} (hP : P = P') (hx : x = x') (hr : r = r') (h : P.run x = r) : P'.run x' = r' :=
  hP ▸ hx ▸ hr ▸ h

set_option maxHeartbeats 2000000 in
/-- **The premises of the data of an entry of the route on a ledger at a tuple of the domain**
(`RouteEntryTupleOpen`), at the fields of `RouteEntryLedgerOpen` before them. -/
def RouteEntryTupOpenAt (ET : RouteEnvTables X) {d₀' : ℕ} (code₀' : (R₀X).Perms ↪ Fin d₀')
    (Γ : Type) [CommGroup Γ]
    [Fintype (CommGroup.torsion Γ)] (k : ℕ) (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (LT : RouteEntryLedgerTables X Γ k val)
    (s₀ : Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a))
    (hF' : ∀ a, Forced (routeTDatum X) (routeTD_laws X (routeTyping X)) (letterCapOf (𝐥𝐨𝐓) ((routeTD X (routeTyping
      X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) a))
    (c₀ : Fin (routeML X).blocks)
    (zstarProgram : Program (Input D × List (Fin (dX))) Bool (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding
      (dX)))) BB)
    (offZ : ∀ (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ}, CExpr.expandVars (XX) (WSOF x) (COF x) =
      some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin (dX), (routeDomPAt X d Cp finite).run (x, List.ofFn z) = true
      → zstarProgram.run (x, List.ofFn z) = false → ∑ ℓ, (if Agrees (textLabelCode (routeTDatum X))
      (routeReaders_le_textLabelCount X) E ℓ ps (List.ofFn z) then RECOF E ℓ else 0) = 0)
    (hc₀ : ∀ c, c ≠ c₀ → (routeTDatum X).readOf ((routeML X).blockUnit c) = 0)
    (hloP : ∀ a, LT.loProgram.run a = (routeEx X).letterOf a)
    (hKs : 1 ≤ LT.Ks)
    (hidBank : ∀ (g₁ : (routeTDatum X).Perms) (t₁ : HX) (g₂ : (routeTDatum X).Perms) (t₂ : HX) (x₀ z₀ x z : (routeML
      X).UnitIdx) (μ : (routeLetters X).K.K), InRowBank LT.Tb.rep (μ • (routeML X).fullBankVecM (storedList
      (routeTDatum X) (routeTwist X (routeTyping X)) g₁ t₁) (storedList (routeTDatum X) (routeTwist X (routeTyping X))
      g₂ t₂) x₀ z₀ x z))
    (hidValL : ∀ (l : HX) (h : (routeTDatum X).Perms) (s : HX) (x : Σ a : Fin (R₀X).letters, Fin ((routeReaders X) a))
      (c₁ : Fin (routeML X).blocks) (c : (routeLetters X).K.K) (r : Fin LT.Tb.n), c ≠ 0 → (routeWL X).idRowL (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeML_size_pos X) l h
      s [x] c₁ = c • LT.Tb.rep r → ∃ g : ScalarLedger Γ k, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) =
      c)
    (hidValE : ∀ (l : HX) (h : (routeTDatum X).Perms) (s : HX) (c₁ : Fin (routeML X).blocks) (c : (routeLetters X).K.K)
      (r : Fin LT.Tb.n), c ≠ 0 → (routeWL X).idRowL (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜)
      (routeTwist X (routeTyping X)) (routeML_size_pos X) l h s [] c₁ = c • LT.Tb.rep r → ∃ g : ScalarLedger Γ k,
      ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
    (hrepL : ∀ (k : Fin ((R₀X)).signature.coupons) (g : (routeTDatum X).Perms) (ρ : ((HX))) (h : (routeTDatum X).Perms)
      (s : ((HX))) (tu : List (Σ a : Fin ((R₀X)).letters, Fin (((routeReaders X)) a))) (col : Fin (routeML X).blocks)
      (eu : tu.map Sigma.fst = ((R₀X)).signature.input k) (ev : (EvenProg.occOutL ((TX)).σ (((TX)).moveSel
      ((routeReaders X)) ((HRX))) (((TX)).outSelL ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X))
      ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎)))) k g ρ h tu).map Sigma.fst = ((R₀X)).signature.output k), routeOccOK
      (routeML X) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
      ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞)) k g ρ h s tu → ∃ r : ((LT.Tb)).Entry,
      ((LT.Tb)).Represents r (((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜)
      ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g h s tu
      (EvenProg.occOutL ((TX)).σ (((TX)).moveSel ((routeReaders X)) ((HRX))) (((TX)).outSelL ((routeReaders X))
      ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎)))) k g ρ h tu) eu ev col))
    (hrepRL : ∀ (k : Fin ((R₀X)).signature.coupons) (ls : List (Fin ((R₀X)).letters)) (hv : ls =
      ((R₀X)).signature.output k) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms ((routeReaders
      X)) (occReadExpr (S := ((R₀X)).signature) k ls hv)) (ρ : ((HX))) (tu : TSel ((routeReaders X))) (col : Fin
      (routeML X).blocks) (eu : tu.map Sigma.fst = ((R₀X)).signature.input k) (ev : (((TX)).outSelL ((routeReaders X))
      ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ρ (occReadExpr k ls hv) ℓ
      tu).map Sigma.fst = ls), routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞)) k ls hv ℓ ρ tu → ∃ r : ((LT.Tb)).Entry, ((LT.Tb)).Represents r (((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ
      (occReadExpr k ls hv) ℓ 1 1 tu (((TX)).outSelL ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ρ (occReadExpr k ls hv) ℓ tu) eu ev col))
    (hKK : LT.K = 𝐃ᵢ.keyK (routeRail X))
    (hleafNodesL : ∀ x : Input D, LeafNodesAt 𝐃ᵢ.leafL 𝐃ᵢ.Zs (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x))
    (hleafFL : ∀ l, LT.leafFlagP.run l = leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) l)
    (hleafPL : LT.leafP = routeLeafTDP LT.Tb (routeWL X) (EvenProg.scalarLedgerOps Γ k))
    (hLKL : LT.LK = routeLeafTDLK LT.Tb (routeWL X) (EvenProg.scalarLedgerOps Γ k))
    (hGlL : LT.Gl = routeGlTD X (routeTyping X))
    (hclL : ∀ N, LT.clP.run N = (stateCl (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD
      X) (routeM₀ X)) N)
    (htrPL : ∀ a N, LT.trProgram.run (a, N) = (stateTrT (routeKeyData X (routeTyping X)) (tablePerm D DL DR C X.fixed
      X.finite) (RouteCurTD X) (routeM₀ X)) a N)
    (hcupL : LT.cupFbP = routeCupFbProgram X LT.Tb (EvenProg.scalarLedgerOps Γ k) 𝐊𝐂𝐎 LT.carries (routeLeafTD LT.Tb (routeWL
      X) 𝐊𝐂𝐎) 𝐥𝐨𝐓 ((routeTD X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj :=
      starRingEnd (routeLetters X).K.K)) (fun _ _ _ => none))
    (hcapL : LT.capFbP = routeCapFbProgram X LT.Tb (EvenProg.scalarLedgerOps Γ k) 𝐊𝐂𝐎 LT.carries (routeLeafTD LT.Tb (routeWL
      X) 𝐊𝐂𝐎) 𝐥𝐨𝐓 ((routeTD X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj :=
      starRingEnd (routeLetters X).K.K)) hF' (fun _ _ _ => none))
    (htrFbL : LT.trFbP = EvenProg.trTablePS (stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed
      X.finite)) (stateCl (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀
      X)) (stateTrT (routeKeyData X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀
      X)) (stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed
      X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (RouteCurTD X) (routeM₀ X)) (routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) (routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) LT.Tb 𝐊𝐂𝐎 LT.carries (routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)
      (EvenProg.scalarLedgerOps Γ k) ((routeTypedLetterTable (routeKeyData X (routeTyping X)).names (routePerm
      X)).flatten) LT.Gl)
    (hFbWL : LT.FbW = fbWTyped (RT := routeTDatum X) (laws := routeTD_laws X (routeTyping X)) (M := routeML X)
      ((routeTypedLetterTable (routeKeyData X (routeTyping X)).names (routePerm X)).flatten)
      𝐥𝐨𝐓 ((routeTD X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd
      (routeLetters X).K.K)) hF' (fun _ _ _ => none) (stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C
      X.fixed X.finite)) (stateCl (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X)
      (routeM₀ X)) (stateTrT (routeKeyData X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X)
      (routeM₀ X)) (stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C
      X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K) (RouteCurTD X) (routeM₀ X)) (routeTpTD_input X (routeTyping X) (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K)) (routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) LT.Tb 𝐊𝐂𝐎 LT.carries (routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)
      (EvenProg.scalarLedgerOps Γ k) LT.Gl)
    (hPtL : 𝐃ᵢ.KeptProbeHypsL (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X)
      (𝐃ᵢ.keyK (routeRail X)) LT.Pt (EvenProg.scalarLedgerOps Γ k).wt (hreaders := HRX) (act := 𝔞))
    (hcarriesL : LT.carries = typedCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
    (hleafPay : ∀ c ∈ routeLeafTDScales (routeWL X) (routeML_size_pos X) LT.Tb.rep, ∃ g : ScalarLedger Γ k, ((val g :
      (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
    (hreadL : ∀ x c' (r : Fin LT.Pt.n), InLines LT.Tb.rep ((routeML X).readRow (routeML_size_pos X) [x] rfl c'
      (LT.Pt.rep r)))
    (hbankTL : ∀ {u v : List (Fin (routeTDatum X).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (routeTDatum
      X).signature u v) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum
      X).readerCount e) (h : (routeTDatum X).Perms) (su sv : SelWord (routeTDatum X)) (eu : su.letters = u) (ev :
      sv.letters = v) (c : Fin (routeML X).blocks), (routeTDatum X).ConsistentNode (routeTD_laws X (routeTyping X)) e
      ℓ → KeepsSel (routeTD_laws X (routeTyping X)) ((𝐊𝐂𝐎)) e → LineExpr (routeML X) e → sv = outSel ((𝐊𝐂𝐎)) e ℓ
      (SelWord.move h su) → InLines ((LT.Tb)).rep (((routeWL X)).fullRowOf (routeML_size_pos X) e ℓ h su sv eu ev c))
    (hinLinesL : ∀ (ρ : HX) {u v : List (Fin (R₀X).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (R₀X).signature u
      v) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeReaders X) e) (h : (routeTDatum
      X).Perms) (s : HX) (tu tv : TSel (routeReaders X)) (eu : tu.letters = u) (ev : tv.letters = v) (c : Fin (routeML
      X).blocks), (routeTDatum X).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TX).dim (TX).σ ((TX).passage
      (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) ρ e ℓ →
      (TX).KeepsSelL (routeReaders X) (HRX) (couponOutLOf (TX) (routeReaders X) (HRX) (𝐮𝐧) (𝐡𝐮𝐧) (𝐈𝐌) (𝐊𝐂𝐎))
      (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 e → (∀ x ∈ (TX).selWord
      (routeReaders X) (HRX) tv (leftLift (TX).σ v ρ), (routeML X).isLine x.1) → tv = (TX).outSelL (routeReaders X)
      (HRX) (couponOutLOf (TX) (routeReaders X) (HRX) (𝐮𝐧) (𝐡𝐮𝐧) (𝐈𝐌) (𝐊𝐂𝐎)) ρ e ℓ ((TX).moveSel (routeReaders X)
      (HRX) h (leftLift (TX).σ u ρ) tu) → InLines LT.Tb.rep ((routeWL X).fullRowOfL (TX) (routeReaders X) (HRX)
      (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c))
    (hcovGL : ∀ E, (∃ i, (routeGateFam (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (routePerm X)
      (routeTypedCouponsOf X (routeTyping X)) 𝐟 𝐜 (tablePerm_dual D DL DR C X.fixed X.finite) (routeCur_perm X
      (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)) i = E) → ∀ (ℓ :
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum X).readerCount E.2.2) (h :
      (routeTDatum X).Perms), ∃ a, LT.Pt.lrep a = (routeMLs X).lmat E.2.2 ℓ h ∧ LT.Pt.lout a = E.2.1)
    (hcovIL : ∀ (x : Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) (t : (routeTDatum X).Perms)
      (c : Fin (routeML X).blocks), ∃ e : LT.Pt.Entry, LT.Pt.Represents e ((routeMLs X).prow
      (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c))
    (hprowBL : ∀ {u v : List (Fin (routeTDatum X).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (routeTDatum
      X).signature u v) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum
      X).readerCount e), u.length ≤ 3 → (routeTDatum X).ConsistentNode (routeTD_laws X (routeTyping X)) e ℓ → ∀ (h :
      (routeTDatum X).Perms) (sv : SelWord (routeTDatum X)) (ev : sv.letters = v), (∀ s ∈ sv, (routeML X).isLine s.1)
      → ∀ c : Fin (routeML X).blocks, InLinesP LT.Pt.rep ((routeMLs X).prow e ℓ h sv ev c))
    (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (XX) (WSOF x) (COF x) = some (⟨[], [], E⟩, ps)) (z : Fin ps.length → Fin (dX))
    (hd : (routeDomPAt X d Cp finite).run (x, List.ofFn z) = true) : Type 1 :=
      RouteEntryTupleOpen (LT.Tb) (EvenProg.scalarLedgerOps Γ k) (LT.Gl) (R₀X) (HX) (dX) (TX) (routeReaders X) (HRX)
      (𝐮𝐧) (𝐡𝐮𝐧) (𝔞) (𝐂₀.lo) (𝐭𝐥) (𝐥𝐨𝐓) (routeSlotTwistR X) (𝐡𝐜𝐔) (𝐡𝐮𝐧𝐥𝐨) (routeWord_hlo X) (routeWord_hdual
      X) (routeWord_hmate X) (routeActsOnSortsR X) (LT.leafP) (LT.LK) (LT.cupFbP) (LT.capFbP) (LT.Pt) (LT.Rd) (LT.clP)
      (LT.trProgram) (routeGateEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt) (routeIdEPT X (EvenProg.scalarLedgerOps Γ k)
      LT.Pt) s₀ (routeGateWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt) (routeIdWBT X (EvenProg.scalarLedgerOps Γ k)
      LT.Pt) ((routeTable X (routeTyping X)).transportLabel) (EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k)
      (routeReaders X) (HX) ((routeWL X).idLetterE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜)
      (routeTwist X (routeTyping X)) LT.Tb)) (EvenProg.emptyTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL
      X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))
      (max (EvenProg.letWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))
      (EvenProg.emptyWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))) (routeOccTP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL
      X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X)))
      (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK (routeML X) ((TX)) ((routeReaders X)) ((HRX))
      (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepL ((textLabelCode (routeTDatum X))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length))) (Finset.univ.sup fun j => ((R₀X).signature.input j).length) (routeRdP
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ
      h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepRL ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1)
      (couponArity ((R₀X)).signature + 1)) (routeRdOP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1) (couponArity
      ((R₀X)).signature + 1)) (routeIslPL LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (R₀X) (dX) (TX) (routeReaders X)
      (HRX) 𝐮𝐧 𝐡𝐮𝐧 𝔞 LT.Pt LT.Rd code₀' (routeLocLP (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) (routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (probeFoldCL (routeTDatum X) LT.Pt (EvenProg.scalarLedgerOps Γ k) (HX) 0 (EvenProg.progOutC (𝐁𝐊))
      (EvenProg.progOutE (𝐁𝐊)) * 3 ^ probeFoldEL (routeTDatum X) LT.Pt (EvenProg.scalarLedgerOps Γ k) (HX) 0
      (EvenProg.progOutC (𝐁𝐊)) (EvenProg.progOutE (𝐁𝐊))) (probeFoldEL (routeTDatum X) LT.Pt
      (EvenProg.scalarLedgerOps Γ k) (HX) 0 (EvenProg.progOutC (𝐁𝐊)) (EvenProg.progOutE (𝐁𝐊))) (𝐋𝐎𝐂
      LT.Pt) (𝐋𝐅𝐇 LT.Pt) (𝐒𝐕𝐏 LT.Pt)) (rtFrProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (R₀X) (dX) (TX) (routeReaders
      X) (HRX) 𝐮𝐧 𝐡𝐮𝐧 𝔞) ((tabOPK ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((𝐮𝐧))
      ((LT.clP)) (s₀) (((routeTable X (routeTyping X)).transportLabel)) (routeStripLP (routeTable X (routeTyping X))
      (routeTable X (routeTyping X)).islandLabel) (stripOP (R₀ := R₀X) LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (dX)
      (TX) (routeReaders X) (HRX) 𝐮𝐧 𝐡𝐮𝐧 (max 𝐃ᵢ.K (((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries)).foldr (fun y m => max m (max
      y.2.1.length y.2.2.length)) 0))) (kfOP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (dX) (TX) (routeReaders X)
      (HRX) 𝐮𝐧 𝐡𝐮𝐧 (⟨𝐥𝐨𝐓, fun _ a => ⟨0, (𝐡𝐮𝐧 a) ▸ 𝐡𝐩 (𝐮𝐧 a)⟩, fun _ => 1⟩ : DecoReading (routeTDatum X)) 𝐈𝐌
      (routeDatumAt X (routeTyping X)).lo 𝐭𝐥 (routeTableSide X).table 𝐊𝐂𝐎 (readerCount_le_textLabelCount (routeTDatum
      X)) (𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries) (𝐃ᵢ.keyK (routeRail X)) ((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries).foldr (fun y m => max m
      ((((routeTableSide X).table y.1 y.2.1 y.2.2).map fun e => (readSlots e).length).getD 0)) 0) (𝐃ᵢ.keyK (routeRail
      X)))).comp (rtFrProgram ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X))
      ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)))) (routeIslandTokP X code₀') (routeCarry X) (InputBits D) (routeEnvIn X d Cp finite
      LT.env) (routeDatumAt X (routeTyping X)).lo (routeDatumAt X (routeTyping X)).lo_dual_datum (routeRail X)
      (routeTableSide X).table ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))
      (textLabelCode (routeTDatum X)) (code₀') (𝐈𝐌) (𝐊𝐂𝐎) (stateCl (routeTD X (routeTyping X)) (tablePerm D DL DR C
      X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (stateTrT (routeKeyData X (routeTyping X)) (tablePerm D DL DR C
      X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (readerCount_le_textLabelCount (routeTDatum X)) (𝐃ᵢ.stripL)
      (LT.carries) (routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎) (routeGateET X (EvenProg.scalarLedgerOps Γ k) LT.Pt) (routeIdET
      X (EvenProg.scalarLedgerOps Γ k) LT.Pt) (routeLeafTDCol LT.Tb (routeWL X)) ((routeWL X).idLetterE (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb) ((routeWL
      X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)
      (𝐥𝐨𝐓) ((routeTD X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd
      (routeLetters X).K.K)) hF' (routeWL X) (routeTwist X (routeTyping X)) (coreCloseL (routeIslandKinds X))
      (coreLocalL (routeIslandKinds X)) (coreLeafL (routeIslandKinds X)) (max ((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries).foldr
      (fun y m => max m ((((routeTableSide X).table y.1 y.2.1 y.2.2).map fun e => (readSlots e).length).getD 0)) 0)
      (𝐃ᵢ.keyK (routeRail X))) (walkFoldCL (routeTDatum X) ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((HX)) (tdCapK0
      (routeTDatum X) ((R₀X))) (EvenProg.progOutC (tdLeafRP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl))
      ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)) (EvenProg.liftInPP (EvenProg.elLRecs
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX)) ((dX)))) ((LT.leafP)) ((LT.LK))
      ((LT.cupFbP)) ((LT.capFbP)) ((LT.Pt)) ((LT.Rd)) ((LT.clP)) ((LT.trProgram)) ((routeGateEPT X (EvenProg.scalarLedgerOps
      Γ k) LT.Pt)) ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) (s₀) ((routeGateWBT X
      (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) (((routeTable X
      (routeTyping X)).transportLabel)) ((EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX)
      ((routeWL X).idLetterE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping
      X)) LT.Tb))) ((EvenProg.emptyTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))) ((max
      (EvenProg.letWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))
      (EvenProg.emptyWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL
      X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X)))
      (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK (routeML X) ((TX)) ((routeReaders X)) ((HRX))
      (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepL ((textLabelCode (routeTDatum X))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)) ((routeRdP
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ
      h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepRL ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1)
      (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1) (couponArity
      ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))))) (EvenProg.progOutE (tdLeafRP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))
      (EvenProg.liftInPP (EvenProg.elLRecs ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX))
      ((dX)))) ((LT.leafP)) ((LT.LK)) ((LT.cupFbP)) ((LT.capFbP)) ((LT.Pt)) ((LT.Rd)) ((LT.clP)) ((LT.trProgram))
      ((routeGateEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt))
      (s₀) ((routeGateWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdWBT X (EvenProg.scalarLedgerOps Γ k)
      LT.Pt)) (((routeTable X (routeTyping X)).transportLabel)) ((EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ
      k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜)
      (routeTwist X (routeTyping X)) LT.Tb))) ((EvenProg.emptyTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL
      X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X))
      LT.Tb))) ((max (EvenProg.letWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE
      (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))
      (EvenProg.emptyWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL
      X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X)))
      (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK (routeML X) ((TX)) ((routeReaders X)) ((HRX))
      (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepL ((textLabelCode (routeTDatum X))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)) ((routeRdP
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ
      h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepRL ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1)
      (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1) (couponArity
      ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))))) (EvenProg.progOutC (𝐈𝐂)) (EvenProg.progOutE (𝐈𝐂)) * (tdCapK1R
      (routeTDatum X) ((HX)) + ((max ((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries).foldr (fun y m => max m ((((routeTableSide
      X).table y.1 y.2.1 y.2.2).map fun e => (readSlots e).length).getD 0)) 0) (𝐃ᵢ.keyK (routeRail X)))) + 1 + 1) ^
      walkFoldEL (routeTDatum X) ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((HX)) (tdCapK0 (routeTDatum X) ((R₀X)))
      (EvenProg.progOutC (tdLeafRP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)) (EvenProg.liftInPP (EvenProg.elLRecs ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX)) ((dX)))) ((LT.leafP)) ((LT.LK)) ((LT.cupFbP))
      ((LT.capFbP)) ((LT.Pt)) ((LT.Rd)) ((LT.clP)) ((LT.trProgram)) ((routeGateEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt))
      ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) (s₀) ((routeGateWBT X (EvenProg.scalarLedgerOps Γ k)
      LT.Pt)) ((routeIdWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) (((routeTable X (routeTyping X)).transportLabel))
      ((EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))
      ((EvenProg.emptyTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))) ((max (EvenProg.letWB LT.Tb
      (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)) (EvenProg.emptyWB LT.Tb
      (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat
      𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌))
      ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX))
      (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK
      (routeML X) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
      ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) hrepL ((textLabelCode (routeTDatum
      X))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)) ((routeRdP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X)
      𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h
      s tu tv eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders
      X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) hrepRL ((textLabelCode (routeTDatum X)))
      (couponArity ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
      (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X)))
      (couponArity ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X))
      ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)))))
      (EvenProg.progOutE (tdLeafRP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)) (EvenProg.liftInPP (EvenProg.elLRecs ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX)) ((dX)))) ((LT.leafP)) ((LT.LK)) ((LT.cupFbP))
      ((LT.capFbP)) ((LT.Pt)) ((LT.Rd)) ((LT.clP)) ((LT.trProgram)) ((routeGateEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt))
      ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) (s₀) ((routeGateWBT X (EvenProg.scalarLedgerOps Γ k)
      LT.Pt)) ((routeIdWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) (((routeTable X (routeTyping X)).transportLabel))
      ((EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))
      ((EvenProg.emptyTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))) ((max (EvenProg.letWB LT.Tb
      (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)) (EvenProg.emptyWB LT.Tb
      (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat
      𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌))
      ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX))
      (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK
      (routeML X) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
      ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) hrepL ((textLabelCode (routeTDatum
      X))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)) ((routeRdP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X)
      𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h
      s tu tv eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders
      X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) hrepRL ((textLabelCode (routeTDatum X)))
      (couponArity ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
      (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X)))
      (couponArity ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X))
      ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)))))
      (EvenProg.progOutC (𝐈𝐂)) (EvenProg.progOutE (𝐈𝐂))) (walkFoldEL (routeTDatum X) ((LT.Tb))
          ((EvenProg.scalarLedgerOps Γ k)) ((HX))
      (tdCapK0 (routeTDatum X) ((R₀X))) (EvenProg.progOutC (tdLeafRP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k))
      ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)) (EvenProg.liftInPP
      (EvenProg.elLRecs ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX)) ((dX)))) ((LT.leafP))
      ((LT.LK)) ((LT.cupFbP)) ((LT.capFbP)) ((LT.Pt)) ((LT.Rd)) ((LT.clP)) ((LT.trProgram)) ((routeGateEPT X
      (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) (s₀) ((routeGateWBT
      X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) (((routeTable X
      (routeTyping X)).transportLabel)) ((EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX)
      ((routeWL X).idLetterE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping
      X)) LT.Tb))) ((EvenProg.emptyTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))) ((max
      (EvenProg.letWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))
      (EvenProg.emptyWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL
      X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X)))
      (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK (routeML X) ((TX)) ((routeReaders X)) ((HRX))
      (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepL ((textLabelCode (routeTDatum X))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)) ((routeRdP
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ
      h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepRL ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1)
      (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1) (couponArity
      ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))))) (EvenProg.progOutE (tdLeafRP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))
      (EvenProg.liftInPP (EvenProg.elLRecs ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX))
      ((dX)))) ((LT.leafP)) ((LT.LK)) ((LT.cupFbP)) ((LT.capFbP)) ((LT.Pt)) ((LT.Rd)) ((LT.clP)) ((LT.trProgram))
      ((routeGateEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt))
      (s₀) ((routeGateWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdWBT X (EvenProg.scalarLedgerOps Γ k)
      LT.Pt)) (((routeTable X (routeTyping X)).transportLabel)) ((EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ
      k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜)
      (routeTwist X (routeTyping X)) LT.Tb))) ((EvenProg.emptyTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL
      X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X))
      LT.Tb))) ((max (EvenProg.letWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE
      (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))
      (EvenProg.emptyWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL
      X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X)))
      (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK (routeML X) ((TX)) ((routeReaders X)) ((HRX))
      (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepL ((textLabelCode (routeTDatum X))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)) ((routeRdP
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ
      h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepRL ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1)
      (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1) (couponArity
      ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))))) (EvenProg.progOutC (𝐈𝐂)) (EvenProg.progOutE (𝐈𝐂)))
      (routeReaders_le_textLabelCount X) (WSOF) (COF) x (List.ofFn z) (P₀ := 𝐏𝐟 x) (P₁ := 𝐏𝐟 x) (D₀ := 𝐃₀𝐟 x
      (List.ofFn z)) (vz := fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT
      (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (κ
      := routeKappaL TT XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x)) (Or := 𝐎𝐄 (List.ofFn z)) (Ir := 𝐈𝐄
      (List.ofFn z)) (letterH := letterCupH 𝐥𝐨𝐓 (decoAlg (typedDecoProgram (TX) (XX).letterOf 𝐭𝐥 (𝐏𝐟 x)) (tdReading
      (𝐃₀𝐟 x (List.ofFn z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x)
      (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn
      z)) h).left) (𝐏𝐟 x) 𝔞 (routeKappaL TT XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x)))) LT.Tb
      (routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)) (vals := typedDecoVals (fun h => (pairValue (routeSlotTwistR X).act
      (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE
      (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (𝐏𝐟 x) 𝔞 (routeKappaL TT XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟
      x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x))) (Ks := LT.Ks) (c := 𝐜𝐟 x) (b := ((routeEnvIn X d Cp finite LT.env).run (x, List.ofFn
      z)).2) (henv := Prod.ext (by kernel_exact_at_goal routeEnvIn_fst X d Cp finite LT.env x (List.ofFn z))
      (by kernel_refl)) (hy := routeEntry_hy X d Cp
      finite x hE z) (e := routeEntryEnvL X d Cp finite code₀' LT x (List.ofFn z)) (he :=
          (routeEntryEnvL_unfold X d Cp finite code₀' LT x
      (List.ofFn z)).symm) (hexp := (routeEnv_hexp X d Cp finite x).symm) (isIslandC := isIslandC
      (coreCloseL (routeIslandKinds X))) (hrep := hrepL) (hrepR := hrepRL) (couponSel :=
      by rw [hcarriesL]; exact routeEntry_couponSel X (routeTD_readerCount_pos X (routeML X))) (hbankT := hbankTL)
      (hleafT := routeLeafTD_rep LT.Tb (routeWL X) 𝐊𝐂𝐎 (kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos
      X (routeML X))) (by rw [hcarriesL]; exact routeEntry_couponSel X (routeTD_readerCount_pos X (routeML X)))
      hbankTL hleafPay) (hHO := memoHOS_walk_datum (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (routePerm X) (routeTypedCouponsOf X (routeTyping X)) 𝐟 𝐜 (routeCur_perm X (routeTyping X)) (routeCur_tr X
      (routeTyping X)) (routeM₀_mem X) (fun m hm => canonName_of_mem (routeBank_name X (routeTyping X) hm))
      (tablePerm_dual D DL DR C X.fixed X.finite) 𝐈𝐌 rfl (routeTableSide_transportTableRead X)
      (routeTableSide_transport_cur X) (routeTableSide_transport_old X) (eraseDecorated (𝐏𝐟 x)) (textLabelCode
      (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X)) (routeTD_rangeSection X (routeTyping X))
      (routeLetters X).conj_emb (routeWL X) (routeMLs X) (kindCouponOut_letters (routeTDatum X)
      (routeTD_readerCount_pos X (routeML X))) (by rw [hcarriesL]; exact routeEntry_couponSel X
                                                     (routeTD_readerCount_pos X (routeML X))) (fun b =>
      by rw [hcarriesL]; exact routeTD_cap_carry X b) (fun b hb => by rw [hcarriesL]; exact routeTD_cup_noCarry X b
                                                                        hb) (fun j hj => routeTD_isLine_dual_of
      (routeML X) (routeML_isLine X) j hj) (hbankTL) (routeLeafTD_rep LT.Tb (routeWL X) 𝐊𝐂𝐎 (kindCouponOut_letters
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (by rw [hcarriesL]; exact routeEntry_couponSel X
                                                                     (routeTD_readerCount_pos X (routeML X))) hbankTL
      hleafPay) (fun x hx M => routeTD_natural_stateTp X (routeTyping X) (routeTD_rangeSection X (routeTyping X))
      (routeTD_laws X (routeTyping X)) (routeM₀_mem X) x hx M) (transportKeepsS_typedCouponOut (routeTD X (routeTyping
      X)) (routeCouponsAt X (routeTyping X)) (routePerm X) (routeTypedCouponsOf X (routeTyping X)) 𝐟 𝐜 (routeCur_perm
      X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X) (routeTD_readerCount_pos X (routeML X))
      (routeTD_currentCounts X (routeTyping X) 𝐟 𝐜 (routeM₀_mem X))) LT.Pt (EvenProg.scalarLedgerOps Γ k) hcovGL
      hcovIL hreadL (stripBank_transport_of_bank (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (routePerm X) (routeTypedCouponsOf X (routeTyping X)) 𝐟 𝐜 (routeCur_perm X (routeTyping X)) (routeCur_tr X
      (routeTyping X)) (routeM₀_mem X) (tablePerm_dual D DL DR C X.fixed X.finite) (routeMLs X) LT.Pt hprowBL)
      (routeFamD₀_dualStarts X _ _ x (List.ofFn z) _ _ _ _) (fun _ => rfl) (𝐎𝐄 (List.ofFn z)) (𝐈𝐄 (List.ofFn
      z)) _ (fun h l σ => ((liftSelReliftTD ((𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable)).letterOf
      (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) 𝐥𝐨𝐓 (routeSlotTwistR X) (𝐏𝐟 x) (𝐃₀𝐟 x
      (List.ofFn z)) 𝐮𝐧 𝐡𝐜𝐔 (fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT
      (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left)
      (routeKappaL TT XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x)) 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (routeWord_hlo X)
      ((routeWord_hdual X)) ((routeWord_hmate X)) (routeActsOnSortsR X)).move h l σ).1) (EvenProg.inPC (TX)
      (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) (routeTableSide X).table) (eraseDecorated (𝐏𝐟 x)))
      (by intro c y off ρ h t σ hw hc hnc; exact (NodesFitB.here _ _ _ _ _ _ hc.1.1).1.1.1.2 hw hnc)
      (by intro c y off ρ h t σ hw hc; exact (NodesFitB.here _ _ _ _ _ _ hc.1.1).2.2)
      (by intro q y off ρ h t σ hc; exact hc.1.2.1.2.1 q rfl) (by intro q y off ρ h t σ hc hr; exact (NodesFitB.here _
                                                                    _ _ _ _ _ hc.1.1).1.2 q rfl hr)
      (by intro c y off ρ h t σ hw hc; exact hc.2 hw)) (ML := routeMLs X) (tableP := 𝐃ᵢ.keptTable) (Qr := fun g σ =>
      StripPairW (eraseDecorated (𝐏𝐟 x)) (routeStripL X) g (DecoSel.den 𝐏𝐓 (𝐃𝐓 (List.ofFn z)) σ) ∧ (StripRefAt
      (eraseDecorated (𝐏𝐟 x)) 𝐏𝐓 (fun y => 𝐮𝐧 ((𝐃𝐓 (List.ofFn z)).lo y)) (routeStripL X) 𝐃ᵢ.stripOf) g σ) (Pi :=
      LT.Pt) (Ri := LT.Rd) (KP := 𝐃ᵢ.keyK (routeRail X)) (LH := (localHKL (textLabelCode (routeTDatum X))
      (readerCount_le_textLabelCount (routeTDatum X)) (routeReaders_le_textLabelCount X) (eraseDecorated (𝐏𝐟 x))
      (𝐃ᵢ.routeWP (routeRail X) (𝐏𝐟 x)) (decoAlg ((typedDecoProgram (TX) ((𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X)
      𝐃ᵢ.keptTable)).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) (𝐏𝐟 x)))
      ((tdReading (𝐃₀𝐟 x (List.ofFn z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR
      X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟
      x) (List.ofFn z)) h).left) (𝐏𝐟 x) 𝔞 (routeKappaL TT XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x)))))
      LT.Pt (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable) (𝐎𝐄 (List.ofFn z)) ((EvenProg.scalarLedgerOps Γ k).wt)
      ((TX).consTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 (routeReaders
      X)) (TX).σ (fun w l => (TX).word w l) ((TX).lmatTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜)
      (routeTwist X (routeTyping X)) (routeReaders X) (HRX) (routeMLs X)))) (SH := (stripSHKL (textLabelCode
      (routeTDatum X)) 𝔞 (EvenProg.inPC (TX) (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) (routeTableSide X).table)
      (eraseDecorated (𝐏𝐟 x))) (EvenProg.outPC (TX) (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) (routeTableSide X).table)
      (eraseDecorated (𝐏𝐟 x))) (eraseDecorated (𝐏𝐟 x)) (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable)
      ((liftSelReliftTD ((𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable)).letterOf (routeTypedLetter (routeKeyData
      X (routeTyping X)).names (routePerm X)) 𝐥𝐨𝐓 (routeSlotTwistR X) (𝐏𝐟 x) (𝐃₀𝐟 x (List.ofFn z)) 𝐮𝐧 𝐡𝐜𝐔 (fun h =>
      (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X))
      (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (routeKappaL TT XE (eraseDecorated
      (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x)) 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (routeWord_hlo X) ((routeWord_hdual X)) ((routeWord_hmate X))
      (routeActsOnSortsR X))) LT.Pt ((typedDecoProgram (TX) ((𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X)
      𝐃ᵢ.keptTable)).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) (𝐏𝐟 x)))
      ((tdReading (𝐃₀𝐟 x (List.ofFn z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR
      X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟
      x) (List.ofFn z)) h).left) (𝐏𝐟 x) 𝔞 (routeKappaL TT XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x))))
      (𝐎𝐄 (List.ofFn z)) (TX).σ 𝐃ᵢ.far 𝐃ᵢ.dualL (nextCapL 𝐃ᵢ.nextPort (𝐃ᵢ.keyK (routeRail X))) (fun y => 𝐮𝐧 ((𝐃𝐓
      (List.ofFn z)).lo y)) (𝐔𝐋) (𝐔𝐋) (refLift
      (TX) 𝐮𝐧 ((typedDecoProgram (TX) ((𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable)).letterOf (routeTypedLetter
      (routeKeyData X (routeTyping X)).names (routePerm X)) (𝐏𝐟 x))) ((tdReading (𝐃₀𝐟 x (List.ofFn z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun
      h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum
      X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (𝐏𝐟 x) 𝔞 (routeKappaL TT XE
      (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x))))) (gateHL (laws := (routeTD_laws X (routeTyping X))) (R₀
      := 𝐂₀.datum 𝐟 𝐜) (TX) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders X) (HRX) (routeMLs X) LT.Pt
      𝐃ᵢ.far 𝐃ᵢ.dualL 𝐃ᵢ.nextPort 𝐃ᵢ.gate (fun a Q => 𝐃ᵢ.gateLabelsL (act := 𝔞) (routeReaders X)
          (fun t => copySlotConj_apply_one
      _ _ t) a Q) (𝐃ᵢ.keyK (routeRail X)) ((EvenProg.scalarLedgerOps Γ k).wt)) (idProbeHL (laws := (routeTD_laws X
      (routeTyping X))) (R₀ := 𝐂₀.datum 𝐟 𝐜) (TX) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders X)
      (HRX) (routeMLs X) LT.Pt ((EvenProg.scalarLedgerOps Γ k).wt)) (idLHL (laws := (routeTD_laws X (routeTyping X)))
      (R₀ := 𝐂₀.datum 𝐟 𝐜) (TX) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders X) (HRX) (routeMLs X)
      LT.Pt (𝐃ᵢ.keyK (routeRail X)) ((EvenProg.scalarLedgerOps Γ k).wt)) (𝐃ᵢ.keyK (routeRail X)))) (PH := (leafHKL
      (textLabelCode (routeTDatum X)) (readerCount_le_textLabelCount (routeTDatum X)) (routeReaders_le_textLabelCount
      X) (eraseDecorated (𝐏𝐟 x)) (𝐃ᵢ.routeWP (routeRail X) (𝐏𝐟 x)) (decoAlg ((typedDecoProgram (TX)
      ((𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable)).letterOf (routeTypedLetter (routeKeyData X (routeTyping
      X)).names (routePerm X)) (𝐏𝐟 x))) ((tdReading (𝐃₀𝐟 x (List.ofFn z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun h => (pairValue
      (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X))
      (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (𝐏𝐟 x) 𝔞 (routeKappaL TT XE
      (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x))))) LT.Pt (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X)
      𝐃ᵢ.keptTable) (𝐎𝐄 (List.ofFn z)) ((EvenProg.scalarLedgerOps Γ k).wt) ((TX).consTL (routeTD_laws X (routeTyping
      X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X)) ((liftSelReliftTD ((𝐂₀.routeExpansion 𝐟
      𝐜 (routeRail X) 𝐃ᵢ.keptTable)).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
      𝐥𝐨𝐓 (routeSlotTwistR X) (𝐏𝐟 x) (𝐃₀𝐟 x (List.ofFn z)) 𝐮𝐧 𝐡𝐜𝐔 (fun h => (pairValue (routeSlotTwistR X).act
      (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE
      (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (routeKappaL TT XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟
      x) (𝐖𝐬𝐟 x) (𝐏𝐟 x)) 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (routeWord_hlo X) ((routeWord_hdual X)) ((routeWord_hmate X)) (routeActsOnSortsR
      X))) ((TX).prowTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X))
      (routeReaders X) (HRX) (routeMLs X)) (𝐃ᵢ.turnKR (routeRail X)))) (HP := by
        rw_kernel (show routeStripL X = 𝐃ᵢ.stripL from (coreStripL_routeCoreOf X).symm)
        exact 𝐃ᵢ.keptProbeHypsL_route (routeRail X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X) 𝐮𝐧 𝐡𝐮𝐧 𝐏𝐓 (𝐃𝐓
            (List.ofFn z)) LT.Pt (EvenProg.scalarLedgerOps Γ k).wt hPtL (textLabelCode (routeTDatum X))
            (readerCount_le_textLabelCount (routeTDatum X)) (routeReaders_le_textLabelCount X) (eraseDecorated (𝐏𝐟 x))
            _ (𝐎𝐄 (List.ofFn z)) (fun g σ => StripPairW (eraseDecorated (𝐏𝐟 x)) 𝐃ᵢ.stripL g (DecoSel.den 𝐏𝐓 (𝐃𝐓
            (List.ofFn z)) σ)) 𝐂𝐎𝐋 (routeCouponLetters X (routeTD_readerCount_pos X (routeML X))) (routeTD_htop X
            𝐃ᵢ.forced (routeReaders X) (eraseDecorated (𝐏𝐟 x))) (routeIslandC_slotsFixL X (routeML X) 𝐃ᵢ 𝐈𝐌 rfl
            (eraseDecorated (𝐏𝐟 x)) (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X)
            (readerCount_le_textLabelCount (routeTDatum X))) (routeActsOnSortsR X) (refCons_typed (TX) 𝐮𝐧
            (XX).letterOf 𝐭𝐥 (𝐏𝐟 x) (𝐃𝐓 (List.ofFn z)) (routeWord_hmate X) (routeWord_hdual X) (routeWord_hlo X)
            𝐡𝐮𝐧𝐥𝐨) (hdual_of_gateLaws (R₀ := R₀X) (D := 𝐃𝐓 (List.ofFn z)) 𝐮𝐧 (TX) 𝐃ᵢ.gateLaws 𝐡𝐮𝐧𝐥𝐨 (fun t => (routeTD X
            (routeTyping X)).lo_dual_datum (f := 𝐟) (conj := 𝐜) t.1) (fun y => routeLifted_lo_untyped (routeTD X
            (routeTyping X)) (routeDatumAt X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeNames_nodup X (routeTyping X))
            (𝐥𝐨𝐓 y)))) (hinPP := fun c _ _ hE =>
      (congrFun (inPC_congr (eraseDecorated (𝐏𝐟 x)) (TX) (X := (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) (routeTableSide
      X).table)) (X' := (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable)) rfl) c).trans (inPC_eq_wordPerm (TX)
      (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable) (eraseDecorated (𝐏𝐟 x)) c hE)) (houtPP := fun c _ _ hE =>
      (congrFun (outPC_congr (eraseDecorated (𝐏𝐟 x)) (TX) (X := (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) (routeTableSide
      X).table)) (X' := (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable)) rfl) c).trans (outPC_eq_wordPerm (TX)
      (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable) (eraseDecorated (𝐏𝐟 x)) c hE)) (htopP := fun c hc hne _ _ hE
      ρ ℓ hcl => (routeTD_htop X 𝐃ᵢ.forced (routeReaders X) (eraseDecorated (𝐏𝐟 x))) c hc hne (𝐃ᵢ.expandVars_kept_leaf
      (routeRail X) (eraseDecorated (𝐏𝐟 x)) c hc hE) ρ ℓ hcl) (hK := 𝐃ᵢ.one_le_keyK (routeRail X)) (hdisj :=
      routeEntry_hdisj X d Cp finite) (hreadT := hreadL) (hmate₀ := routeWord_hmate X) (hA := routeTwist_laws X
      (routeTyping X)) (hTw := routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) (tablePerm_dual D
      DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X))) (hR := SlotTwist.twists_readers (routeSlotTwistR X))
      (hact := fun g => copySlotConj_one _ _ g) (hlet := fun l g s x c hx => WordLines.idLetterE_rep_of_bank (routeWL
      X) (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb
      (routeTwist_laws X (routeTyping X)) (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
      (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X))) (SlotTwist.twists_readers
      (routeSlotTwistR X)) hidBank hidValL l g s x c hx) (hemp := fun l g s c => WordLines.idEmptyE_rep_of_bank
      (routeWL X) (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb
      (routeTwist_laws X (routeTyping X)) (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
      (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X))) (SlotTwist.twists_readers
      (routeSlotTwistR X)) hidBank hidValE l g s c) (hinI := (fun l g s tu c hx => (routeWL X).inLines_idRowL (TX)
      (routeReaders X) (HRX) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping X))
      (routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed
      X.finite) (routeTD_laws X (routeTyping X))) (SlotTwist.twists_readers (routeSlotTwistR X)) LT.Tb.rep hidBank l g
      s tu (fun a ha l' => hx l' a ha) c)) (hinP := fun c _ _ h => inPC_eq_wordPerm _ _ _ c h) (houtP := fun c _ _ h
      => outPC_eq_wordPerm _ _ _ c h) (htop := routeTD_htop X 𝐃ᵢ.forced (routeReaders X) (eraseDecorated (𝐏𝐟 x))) (hcf
      := routeEntry_hcf X d Cp finite x) (hbrP := tablesAll_imp (fun _ _ _ hl => 𝐃ᵢ.keptTable_eq hl) (𝐜𝐟 x)
      ((leafNodesAt_iff_tablesAll 𝐃ᵢ.leafL 𝐃ᵢ.Zs (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x)).1 (routeEntry_leafNodes X d Cp finite
      x))) (lo := stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)) (tp := stateTpT
      (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite)
      (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (RouteCurTD X) (routeM₀ X)) (tin := routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) (tout := routeTpTD_output X (routeTyping X) (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K)) (K := LT.K) (hisl := routeIslandTokP_tokens X code₀') (Qn := fun s y
      off ρ => (𝐐𝐄 (List.ofFn z)) s y off ρ ∧ CapShapeQ TT (eraseDecorated (𝐏𝐟 x)) 𝐂₀.lo 𝐭𝐥 𝐏𝐓 (routeTable X
      (routeTyping X)).transportLabel (routeRail X) (𝐎𝐄 (List.ofFn z)) (𝐈𝐄 (List.ofFn z)) s y off ρ) (Qb := fun s y
      off ρ => (𝐐𝐄 (List.ofFn z)) s y off ρ ∧ CapOffQ (eraseDecorated (𝐏𝐟 x)) (routeRail X) s y off ρ ∧ CapShapeQ TT
      (eraseDecorated (𝐏𝐟 x)) 𝐂₀.lo 𝐭𝐥 𝐏𝐓 (routeTable X (routeTyping X)).transportLabel (routeRail X) (𝐎𝐄 (List.ofFn
      z)) (𝐈𝐄 (List.ofFn z)) s y off ρ) (Qo := fun s y off ρ => (𝐐𝐄 (List.ofFn z)) s y off ρ ∧ CoreTab (coreCloseL
      (routeIslandKinds X)) (coreLocalL (routeIslandKinds X)) (coreStripL (routeIslandKinds X)) (coreLeafL
      (routeIslandKinds X)) 𝐃ᵢ.Zs (eraseDecorated (𝐏𝐟 x)) (routeTable X (routeTyping X)).transportLabel s ∧
      (IsWordNode s → (fun g σ => StripPairW (eraseDecorated (𝐏𝐟 x)) (routeStripL X) g (DecoSel.den 𝐏𝐓 (𝐃𝐓 (List.ofFn
      z)) σ) ∧ (StripRefAt (eraseDecorated (𝐏𝐟 x)) 𝐏𝐓 (fun y => 𝐮𝐧 ((𝐃𝐓 (List.ofFn z)).lo y)) (routeStripL X)
      𝐃ᵢ.stripOf) g σ) s ((𝐎𝐄 (List.ofFn z)) off))) (TL := TDWalkLaws.mono (routeQt_tdWalkLaws (R₀ := (𝐂₀).datum (𝐟)
      (𝐜)) TT (routeReaders X) (𝐡𝐫₀) (𝐮𝐧) (𝐡𝐮𝐧) (𝔞) _ _ (𝐡𝐮𝐧𝐥𝐨) (routeActsOnSortsR X) (rw_hc (𝐂) (𝐟) (𝐜) (routePerm X)
      (𝐂₀) (routeTwist X (routeTyping X)) (𝔞) (routeReaders X) (𝐡𝐫₀) (textLabelCode (routeTDatum X)) (datumExpansionAt
      (R := (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide
      X).table)) (𝐭𝐥) (𝐥𝐨𝐓) (𝐮𝐧) (𝐡𝐮𝐧𝐥𝐨) (𝐡𝐜𝐔) (routeSlotTwistR X) (𝐏𝐟 x) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐃₀𝐟 x)
      (routeWord_hlo X) (routeWord_hdual X) (routeWord_hmate X) (List.ofFn z)) (𝐈𝐌) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟)
      (conj := 𝐜)) (routeRail X) ((routeTableSide X).table) (eraseDecorated (𝐏𝐟 x)) (𝐊𝐂𝐎) (stateCl (routeTD X
      (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (stateTrT (routeKeyData X
      (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) ((routeTable X (routeTyping
      X)).transportLabel) (readerCount_le_textLabelCount (routeTDatum X)) (𝐂𝐎𝐋) (textLabelCode (routeTDatum X))
      (routeTwist X (routeTyping X)) (𝐥𝐨𝐓) (𝐭𝐥) (routeReaders_le_textLabelCount X) (𝐰𝐩𝐟 x) ((routeTD X (routeTyping
      X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
      (routeWord_hlo X) (routeWord_hmate X) (routeWord_hdual X) (fun ρ a => routeTypedCoupon_cup_lo
      (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) ρ a) (kindCouponOut_letters
      (routeTDatum X) (routeTD_readerCount_pos X (routeML X))) (couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X
      (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X))
      (kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))) (routeCouponLetters X
      (routeTD_readerCount_pos X (routeML X))) ((routeTwist_laws X (routeTyping X)).one) (fun g => copySlotConj_one _
      _ g) (routeTableSide_untwisted X) (fun l _ u v e he ρ hU => LiftedLetters.forcedR_typedImage (routeCouponImage
      (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D DL DR C X.fixed X.finite) (routeDatum_rangeSection X
      (routeTyping X)) (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl)) (routeTD_laws X
      (routeTyping X)) (routeTwist X (routeTyping X)) (routeTwist_laws X (routeTyping X)).one ρ e hU
      ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one (routeML X) (routeML_lineOld X) (fun x =>
      ((routeDesignAt X d Cp finite).replay.run x).1) (fun x => (routeFinal_terminal X d Cp finite
      x).wellFormed.recipes) (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp finite)).forced l u v e he))
      (natural_stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M => routeTD_natural_stateTp X (routeTyping X)
          (routeTD_rangeSection X (routeTyping
      X)) (routeTD_laws X (routeTyping X)) (routeM₀_mem X) x hx M)) (fun _ N g s₀ s₁ h₀ h₁ =>
      transportKeepsS_typedCouponOut (TD := routeTD X (routeTyping X)) (s := tablePerm D DL DR C X.fixed X.finite)
      (cur := RouteCurTD X) (m₀ := routeM₀ X) (H := routeCouponsAt X (routeTyping X)) (hTC := routeTypedCouponsOf X
      (routeTyping X)) (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
      (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
      (routeTD_readerCount_pos X (routeML X)) (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem X)) _ N g s₀
      s₁ h₀ h₁) ((fun _ a b e he ρ hU i fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i fb hpw) x) (𝐎𝐄
      (List.ofFn z)) (𝐈𝐄 (List.ofFn z)) (fun _ _ => rfl) (XE).letterOf (𝐏𝐟 x) (rw_hr (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)
      (routeTwist X (routeTyping X)) (𝔞) (routeReaders X) (𝐡𝐫₀) (textLabelCode (routeTDatum X)) (datumExpansionAt (R
      := (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide X).table))
      (𝐭𝐥) (𝐥𝐨𝐓) (𝐮𝐧) (𝐡𝐮𝐧) (𝐡𝐮𝐧𝐥𝐨) (𝐡𝐜𝐔) (routeSlotTwistR X) (𝐏𝐟 x) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐃₀𝐟 x) (routeWord_hlo X)
      (routeWord_hdual X) (List.ofFn z)) (letters_den_retypeRef (T := TT) (lo := (XX).letterOf) (tl := 𝐭𝐥)
          (loT := 𝐥𝐨𝐓) (P := 𝐏𝐟
            x) (D₀ := 𝐃₀𝐟 x (List.ofFn z)) (untyped := 𝐮𝐧) (hcount := 𝐡𝐜𝐔) (vals := (fun h => (pairValue
            (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X))
            (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left)) (κ := (routeKappaL TT XE
            (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x))) (hun := 𝐡𝐮𝐧)
                (hunlo := fun l a => by kernel_exact_at_goal 𝐡𝐮𝐧𝐥𝐨 l a) (hlo :=
            routeWord_hlo X) (hdual := routeWord_hdual X) (hmate := routeWord_hmate X)) (𝐃ᵢ).stripL
                (fun _ _ _ _ h => h.1) (fun t _ off ρ hq _ l a b ht hl hsl e hU ℓ he hlet hℓ =>
      routeStrips_keep_oracle (PT := typedDecoProgram (routeLiftedU (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)) (datumExpansionAt
      (R := (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide
      X).table)).letterOf (𝐭𝐥) (𝐏𝐟 x)) (DT := rwDT (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀) (routeTwist X (routeTyping X)) (𝔞)
      (routeReaders X) (𝐡𝐫₀) (textLabelCode (routeTDatum X)) (datumExpansionAt (R := (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo
      (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) ((routeTableSide X).table)) (𝐥𝐨𝐓) (𝐮𝐧) (𝐡𝐜𝐔)
      (routeSlotTwistR X) (𝐏𝐟 x) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐃₀𝐟 x) (List.ofFn z)) (𝐃ᵢ) (𝐈𝐌)
      (readerCount_le_textLabelCount (routeTDatum X)) (𝐊𝐂𝐎) (kindCouponOut_letters (routeTDatum X)
      (routeTD_readerCount_pos X (routeML X))) (eraseDecorated (𝐏𝐟 x)) ((routeTable X (routeTyping X)).transportLabel)
      (𝐎𝐄 (List.ofFn z)) t off ρ (hq.2 (by subst ht; trivial)) l a b ht hl hsl e hU ℓ he hℓ _ hlet) (Qt := fun t y off
      ρ => (𝐐𝐄 (List.ofFn z)) t y off ρ ∧ isStripT (𝐃ᵢ).stripL ((routeTable X (routeTyping X)).transportLabel) t =
      false) (fun _ _ _ _ h => h.1)) (fun _ _ _ _ h => ⟨h.1.1, h.2.1⟩) (fun _ _ _ _ h => h.1)) (hout := fun c hc {_E}
      {_ps} hE ρ ℓ y off h₁ h₂ h₃ h₄ σ tu h₅ h₆ hOI => by subst h₅; exact route_hout_leaves_r (C := 𝐂) (f := 𝐟) (conj :=
                                                            𝐜) (s := routePerm X) (laws := routeTD_laws X (routeTyping
                                                            X)) (C₀ := 𝐂₀) (A := routeTwist X (routeTyping X)) (act :=
                                                            𝔞) (readers := routeReaders X) (hreaders := 𝐡𝐫₀) (code :=
                                                            textLabelCode (routeTDatum X)) (hrd :=
                                                            readerCount_le_textLabelCount (routeTDatum X)) (hrL :=
                                                            routeReaders_le_textLabelCount X) (M := routeML X) (hd₀ :=
                                                            𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜)) (rail := routeRail
                                                            X) (table₀ := (routeTableSide X).table) (couponOutL :=
                                                            𝐂𝐎𝐋) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧)
                                                            (hunlo := 𝐡𝐮𝐧𝐥𝐨) (hS := routeActsOnSortsR X) (hcount :=
                                                            𝐡𝐜𝐔) (hτ := routeSlotTwistR X) (P := 𝐏𝐟
                                                            x) (c := 𝐜𝐟 x) (mk := 𝐦𝐤𝐟 x) (Ws := 𝐖𝐬𝐟 x)
                                                            (wp := 𝐰𝐩𝐟 x) (D₀ := 𝐃₀𝐟 x) (I := 𝐈𝐌)
                                                            (couponOut := 𝐊𝐂𝐎) (cl := stateCl (routeTD X (routeTyping
                                                            X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X)
                                                            (routeM₀ X)) (tr := stateTrT (routeKeyData X (routeTyping
                                                            X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X)
                                                            (routeM₀ X)) (trLabel := (routeTable X (routeTyping
                                                            X)).transportLabel) (Or := fun Y => 𝐎𝐄 Y)
                                                                (IrB := fun Y => 𝐈𝐄 Y) (D := 𝐃ᵢ) (hd' :=
                                                            (routeTD X (routeTyping X)).lo_dual_datum (f :=
                                                            rangeSection (routeLetters X).K) (conj := starRingEnd
                                                            (routeLetters X).K.K)) (hlo := routeWord_hlo X) (hmate :=
                                                            routeWord_hmate X) (hdual := routeWord_hdual X) (hcup :=
                                                            fun ρ a => routeTypedCoupon_cup_lo (routeTypedCouponsOf X
                                                            (routeTyping X)) (tablePerm_dual D DL DR C X.fixed
                                                            X.finite) ρ a) (couponLetters := kindCouponOut_letters
                                                            (routeTDatum X) (routeTD_readerCount_pos X (routeML X)))
                                                            (hco := couponOutLOf_spec _ _ _ _ _ _ _ (routeUntyped_lo X
                                                            (routeTyping X) (rangeSection (routeLetters X).K)
                                                            (starRingEnd (routeLetters X).K.K) (routePerm X))
                                                            (kindCouponOut_letters (routeTDatum X)
                                                            (routeTD_readerCount_pos X (routeML X)))) (hcoL :=
                                                            routeCouponLetters X (routeTD_readerCount_pos X (routeML
                                                            X))) (hA1 := (routeTwist_laws X (routeTyping X)).one)
                                                            (hact := fun g => copySlotConj_one _ _ g) (htabU :=
                                                            routeTableSide_untwisted X) (forcedT := fun l _ u v e he ρ
                                                            hU => LiftedLetters.forcedR_typedImage (routeCouponImage
                                                            (routeTypedCouponsOf X (routeTyping X)) (tablePerm_dual D
                                                            DL DR C X.fixed X.finite) (routeDatum_rangeSection X
                                                            (routeTyping X)) (routeTD_rangeSection X (routeTyping X))
                                                            (RingHom.id _) (fun _ => rfl)) (routeTD_laws X
                                                            (routeTyping X)) (routeTwist X (routeTyping X))
                                                            (routeTwist_laws X (routeTyping X)).one ρ e hU
                                                            ((routeIslandCReplayOld X (routeTwist_laws X (routeTyping
                                                            X)).one (routeML X) (routeML_lineOld X) (fun x =>
                                                            ((routeDesignAt X d Cp finite).replay.run x).1) (fun x =>
                                                            (routeFinal_terminal X d Cp finite x).wellFormed.recipes)
                                                            (routeFinal_typed X d Cp finite) (route_shapes_at X d Cp
                                                            finite)).forced l u v e he)) (natural :=
                                                                natural_stateTpT (routeTD X (routeTyping X))
                                                                    (routeCouponsAt X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun x hx M => routeTD_natural_stateTp X (routeTyping X)
                                                            (routeTD_rangeSection X (routeTyping X)) (routeTD_laws X
                                                            (routeTyping X)) (routeM₀_mem X) x hx M)) (keeps := fun _
                                                            N g s₀ s₁ h₀ h₁ => transportKeepsS_typedCouponOut (TD :=
                                                            routeTD X (routeTyping X)) (s := tablePerm D DL DR C
                                                            X.fixed X.finite) (cur := RouteCurTD X) (m₀ := routeM₀ X)
                                                            (H := routeCouponsAt X (routeTyping X)) (hTC :=
                                                            routeTypedCouponsOf X (routeTyping X)) (f := rangeSection
                                                            (routeLetters X).K) (conj := starRingEnd (routeLetters
                                                                X).K.K)
      (routeCur_perm X (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)
      (routeTD_readerCount_pos X (routeML X))
                                                            (routeTD_currentCounts X (routeTyping X) _ _ (routeM₀_mem
                                                            X)) _ N g s₀ s₁ h₀ h₁) (htrans := (fun _ a b e he ρ hU i
                                                            fb hpw => routeTransportNodeT X _ rfl _ _ a b e he ρ hU i
                                                            fb hpw) x) (hwp := fun _ _ => rfl) (Qw := fun _ _ => True)
                                                            (List.ofFn z) c hc hE ρ ℓ y off h₁ h₂ (oracleFits_weaken
                                                            (fun _ _ _ => trivial) c off h₃) h₄ σ h₆
                                                            ⟨nodesFit_of_isLeaf _ c hc y off ρ ((NodesFit.here _ c y
                                                            off ρ hOI.2.2 hc).elim (fun h => h.1.1) (fun h => h.1)),
                                                            hOI.2.1⟩) (hC0 :=
      by apply tdWalkC_root; exacts [(nodesFitB_mono_left _ _ _ _ _ (by intro _ _ _ _ h; exact ⟨⟨h.1.1.1.1, h.1.1.2⟩,
                                                                          h.1.1.1.2, h.2⟩) _ _ _ _
           (nodesFitB_mono_cores _ _ _ _ _ _ _ _ _ (by intro J hJ hi e _ _ _ he h; exact ⟨h.1.1, routeEntry_coreTab X
                                                         d Cp finite x J hJ hi e he, h.2⟩) (nodesFitB_tdLeafOK _ _
           (coreL := fun l => decide (l ≠ (routeTable X (routeTyping X)).transportLabel)) (routeTable X (routeTyping
           X)).transportLabel (fun l hl => decide_eq_true hl) _ _ _ _ _ _
           (by unfold routeFamCf; exact routeEntry_coreTablesIn X (routeFinal_terminal X d Cp finite x)
                 (route_shapes_at X d Cp finite x) _
                 _) (nodesFitB_conj _ _ _ _ _ _ (nodesFitB_conj _ _ _ _ _ _ (routeEntry_rootFit X d Cp finite LT.env x
           (List.ofFn z) (routeDomPAt_dom X d Cp finite x _ hd)) (routeEntry_capFit X d Cp finite LT.env x (List.ofFn
               z))) (nodesFit_oracleFits
           _ _ _ _ _ (oracleFits_stripRefAt (StripRefAt (eraseDecorated (𝐏𝐟 x)) 𝐏𝐓 (fun y => 𝐮𝐧 ((𝐃𝐓 (List.ofFn z)).lo
           y)) (routeStripL X) 𝐃ᵢ.stripOf) (𝐜𝐟 x) 0 (oracleFits_congr (𝐜𝐟 x) 0 (fun k _ hk => ((routeOracleExt_of_lt
           𝐂₀ 𝐟 𝐜 (routeRail X) (routeTableSide X).table TT (HRX) (eraseDecorated (𝐏𝐟 x)) (𝐏𝐟 x) (𝐓𝐦𝐟 x) (fun m =>
           (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐨𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum
           X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) m).left) (fun l =>
           LT.leafFlagP.run l) (𝐜𝐟 x) (Nat.zero_add (nWord (𝐜𝐟 x)) ▸ hk)).symm : (𝐎𝐑 (List.ofFn z)) k = (𝐎𝐄 (List.ofFn
           z)) k)) (rwOracleFits_strip (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (C₀ := 𝐂₀) (A := routeTwist X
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
               (routeEntry_stripRefShapes X d Cp finite x
           (List.ofFn z) (fun l => LT.leafFlagP.run l) (routeEnv_closed X d Cp finite x).choose_spec.choose_spec 𝐃ᵢ
           (fun l h => by rw [← coreStripL_routeCoreOf X] at h; exact h) _ (fun z l => (congrArg 𝐮𝐧 (routeWord_hlo X z
           l)).trans (𝐡𝐮𝐧𝐥𝐨 l _))))))))), blocksFit_and _ _ _ _ _ _ _ _ _ _ _ (blocksFit_of_nodesFitB _ _ _ _ _ _
           (by intro _ _ _ _ h; exact ⟨h.1.1.1.1.1, h.1.1.1.1.2⟩) _ _ _ _ (nodesFitB_mono_cores _ _ _ _ _
           _ _ _ _ (by intro J hJ hi e _ _ _ he h; exact ⟨h.1.1, routeEntry_coreTab X d Cp finite x J hJ hi e he,
                         h.2⟩) (nodesFitB_tdLeafOK _ _ (coreL := fun l => decide (l ≠ (routeTable X (routeTyping
           X)).transportLabel)) (routeTable X (routeTyping X)).transportLabel (fun l hl => decide_eq_true hl) _ _ _ _
           _ _ (by unfold routeFamCf; exact routeEntry_coreTablesIn X (routeFinal_terminal X d Cp finite x)
                     (route_shapes_at X d Cp finite
                     x) _ _) (nodesFitB_conj _ _ _ _ _ _ (nodesFitB_conj _ _ _ _ _ _ (routeEntry_rootFit X d Cp finite
           LT.env x (List.ofFn z) (routeDomPAt_dom X d Cp finite x _ hd)) (routeEntry_capFit X d Cp finite LT.env x
               (List.ofFn z)))
           (nodesFit_oracleFits _ _ _ _ _ (oracleFits_stripRefAt (StripRefAt (eraseDecorated (𝐏𝐟 x)) 𝐏𝐓 (fun y => 𝐮𝐧
           ((𝐃𝐓 (List.ofFn z)).lo y)) (routeStripL X) 𝐃ᵢ.stripOf) (𝐜𝐟 x) 0 (oracleFits_congr (𝐜𝐟 x) 0 (fun k _ hk =>
           ((routeOracleExt_of_lt 𝐂₀ 𝐟 𝐜 (routeRail X) (routeTableSide X).table TT (HRX) (eraseDecorated (𝐏𝐟 x)) (𝐏𝐟
           x) (𝐓𝐦𝐟 x) (fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐨𝐟 x) (liftLeaf TT
           (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z))
           m).left) (fun l => LT.leafFlagP.run l) (𝐜𝐟 x) (Nat.zero_add (nWord (𝐜𝐟 x)) ▸ hk)).symm : (𝐎𝐑 (List.ofFn z))
           k = (𝐎𝐄 (List.ofFn z)) k)) (rwOracleFits_strip (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (C₀ := 𝐂₀)
           (A := routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X) (hreaders := 𝐡𝐫₀) (code :=
           textLabelCode (routeTDatum X)) (X := XX) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount := 𝐡𝐜𝐔) (hreaders₀ :=
           𝐡𝐫₀) (hτ := routeSlotTwistR X) (P := 𝐏𝐟 x) (c := 𝐜𝐟 x) (mk := 𝐦𝐤𝐟 x) (Tm := 𝐓𝐦𝐟 x) (Ws := 𝐖𝐬𝐟 x) (Wo := 𝐖𝐨𝐟
           x) (wp := 𝐰𝐩𝐟 x) (D₀ := 𝐃₀𝐟 x) (stripL := routeStripL X) (hE := (routeEnv_closed X d Cp finite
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
               (routeEntry_stripRefShapes X d Cp finite x
           (List.ofFn z) (fun l => LT.leafFlagP.run l) (routeEnv_closed X d Cp finite x).choose_spec.choose_spec 𝐃ᵢ
           (fun l h => by rw [← coreStripL_routeCoreOf X] at h; exact h) _ (fun z l => (congrArg 𝐮𝐧 (routeWord_hlo X z
           l)).trans (𝐡𝐮𝐧𝐥𝐨 l _))))))))) (blocksFit_and _ _ _ _ _ _ _ _ _ _ _ (blocksFit_capsOff _ _ _ _ _ _
           (routeEntry_capsOffRailsC X d Cp finite x) _ _ _) (blocksFit_of_nodesFitB _ _ _ _ _ _
           (by intro _ _ _ _ h; exact h.1.1.2) _ _ _ _ (nodesFitB_mono_cores _ _ _ _ _
           _ _ _ _ (by intro J hJ hi e _ _ _ he h; exact And.intro h.1.1 (And.intro (routeEntry_coreTab X d Cp finite x
           J hJ hi e
           he) h.2)) (nodesFitB_tdLeafOK _ _ (coreL := fun l => decide (l ≠ (routeTable X (routeTyping
           X)).transportLabel)) (routeTable X (routeTyping X)).transportLabel (fun l hl => decide_eq_true hl) _ _ _ _
           _ _ (by unfold routeFamCf; exact routeEntry_coreTablesIn X (routeFinal_terminal X d Cp finite x)
                     (route_shapes_at X d Cp finite
                     x) _ _) (nodesFitB_conj _ _ _ _ _ _ (nodesFitB_conj _ _ _ _ _ _ (routeEntry_rootFit X d Cp finite
           LT.env x (List.ofFn z) (routeDomPAt_dom X d Cp finite x _ hd)) (routeEntry_capFit X d Cp finite LT.env x
               (List.ofFn z)))
           (nodesFit_oracleFits _ _ _ _ _ (oracleFits_stripRefAt (StripRefAt (eraseDecorated (𝐏𝐟 x)) 𝐏𝐓 (fun y => 𝐮𝐧
           ((𝐃𝐓 (List.ofFn z)).lo y)) (routeStripL X) 𝐃ᵢ.stripOf) (𝐜𝐟 x) 0 (oracleFits_congr (𝐜𝐟 x) 0 (fun k _ hk =>
           ((routeOracleExt_of_lt 𝐂₀ 𝐟 𝐜 (routeRail X) (routeTableSide X).table TT (HRX) (eraseDecorated (𝐏𝐟 x)) (𝐏𝐟
           x) (𝐓𝐦𝐟 x) (fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐨𝐟 x) (liftLeaf TT
           (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z))
           m).left) (fun l => LT.leafFlagP.run l) (𝐜𝐟 x) (Nat.zero_add (nWord (𝐜𝐟 x)) ▸ hk)).symm : (𝐎𝐑 (List.ofFn z))
           k = (𝐎𝐄 (List.ofFn z)) k)) (rwOracleFits_strip (C := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X) (C₀ := 𝐂₀)
           (A := routeTwist X (routeTyping X)) (act := 𝔞) (readers := routeReaders X) (hreaders := 𝐡𝐫₀) (code :=
           textLabelCode (routeTDatum X)) (X := XX) (tl := 𝐭𝐥) (loT := 𝐥𝐨𝐓) (un := 𝐮𝐧) (hcount := 𝐡𝐜𝐔) (hreaders₀ :=
           𝐡𝐫₀) (hτ := routeSlotTwistR X) (P := 𝐏𝐟 x) (c := 𝐜𝐟 x) (mk := 𝐦𝐤𝐟 x) (Tm := 𝐓𝐦𝐟 x) (Ws := 𝐖𝐬𝐟 x) (Wo := 𝐖𝐨𝐟
           x) (wp := 𝐰𝐩𝐟 x) (D₀ := 𝐃₀𝐟 x) (stripL := routeStripL X) (hE := (routeEnv_closed X d Cp finite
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
               (routeEntry_stripRefShapes X d Cp finite x
           (List.ofFn z) (fun l => LT.leafFlagP.run l) (routeEnv_closed X d Cp finite x).choose_spec.choose_spec 𝐃ᵢ
           (fun l h => by rw [← coreStripL_routeCoreOf X] at h; exact h) _ (fun z l => (congrArg 𝐮𝐧 (routeWord_hlo X z
           l)).trans (𝐡𝐮𝐧𝐥𝐨 l _)))))))))), (fun h' => by have h := Option.some.inj (hE.symm.trans ((routeEnv_hexp X d
                                                            Cp finite x).trans h')); rw [← (Prod.mk.inj h).1])])
      (couponLettersL := routeCouponLetters X (routeTD_readerCount_pos X (routeML X))) (hX := rfl) (hLWout := fun k =>
      (output_length_le_tdCapK0 (routeTDatum X) (R₀X) k).trans (Nat.le_add_left _ _)) (hLWtab := tableWord_le_of_cores
      (routeTableSide X).table (eraseDecorated (𝐏𝐟 x)) (routeTable X (routeTyping X)).transportLabel 𝐃ᵢ.closeL
      𝐃ᵢ.localL 𝐃ᵢ.stripL 𝐃ᵢ.leafL (isIslandC 𝐃ᵢ.closeL) 𝐃ᵢ.Zs 𝐃ᵢ.K _ (𝐜𝐟 x)
      (by unfold routeFamCf; exact routeEntry_coreTablesIn X (routeFinal_terminal X d Cp finite x)
            (route_shapes_at X d Cp finite x) _ _)
      (by intro J hJ hi l a b he; exact routeEntry_coreTab X d Cp finite x J hJ hi _ he) 𝐃ᵢ.hout 𝐃ᵢ.K_leaf
      (by unfold tdCapLWK; have h₁ : 𝐃ᵢ.K ≤ 𝐃ᵢ.keyK (routeRail X) := le_max_left _ _; have h₂ := le_max_right
            ((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries).foldr (fun y m => max m ((((routeTableSide X).table y.1 y.2.1 y.2.2).map
            fun e => (readSlots e).length).getD 0)) 0) (𝐃ᵢ.keyK (routeRail X)); omega)) (hLWstrip := fun l a b _ _ _
      hl hst off ρ _ hC e' he => (𝐃ᵢ.stripPort_le_runs hst he 𝐏𝐓 (𝐃𝐓 (List.ofFn z)) ((𝐎𝐄 (List.ofFn z)) off) (fun W =>
      (TT).word W ρ) (fun W => (TT).length_word W ρ) 𝐃ᵢ.tdFar 𝐃ᵢ.tdDual (fun W hW => (NodesFit.here _ _ _ off ρ
      hC.1).1.2 (by trivial) l a b rfl hst hl W hW)).imp fun _ ⟨z', h₁, h₂⟩ => ⟨z', h₁, h₂.trans (Nat.add_le_add_left
      (by unfold tdCapLWK; have h₁ : 𝐃ᵢ.K ≤ 𝐃ᵢ.keyK (routeRail X) := le_max_left _ _; have h₂ := le_max_right
            ((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries).foldr (fun y m => max m ((((routeTableSide X).table y.1 y.2.1 y.2.2).map
            fun e => (readSlots e).length).getD 0)) 0) (𝐃ᵢ.keyK (routeRail X)); omega) _)⟩) (htab :=
      (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).1) (hT :=
      by rw [routeEntryEnvL_base X d Cp finite code₀' LT x (List.ofFn z)]; have hGl : LT.env.Gl = routeGlTD X
           (routeTyping X) := hGlL; have hlp : LT.env.leafP = routeLeafTDP LT.Tb
           (routeWL X) (EvenProg.scalarLedgerOps Γ k) := hleafPL; have hlk : LT.env.LK = routeLeafTDLK LT.Tb (routeWL
           X) (EvenProg.scalarLedgerOps Γ k) := hLKL; kernel_exact_at_goal (routeEntry_hT X d Cp finite
           LT.env hloP hKs x (List.ofFn z) ((routeTypedLetterTable (routeKeyData X (routeTyping X)).names (routePerm
           X)).flatten) (routeTypedLetter_mem (routeDatumAt X (routeTyping X)) (routePerm X)) 𝐥𝐨𝐓 ((routeTD X
           (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters
           X).K.K)) hF' (fun _ _ _ => none) (stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed
           X.finite)) (stateCl (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X)
           (routeM₀ X)) (stateTrT (routeKeyData X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD
           X) (routeM₀ X)) (stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR
           C X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd
           (routeLetters X).K.K) (RouteCurTD X) (routeM₀ X)) (routeTpTD_input X (routeTyping X) (rangeSection
           (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) (routeTpTD_output X (routeTyping X) (rangeSection
           (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) 𝐊𝐂𝐎 LT.carries (routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)
           hcupL hcapL htrFbL hFbWL (leafCol := routeLeafTDCol LT.Tb (routeWL X))
           (by rw [hlp]; exact routeLeafTDP_run LT.Tb (routeWL X) (EvenProg.scalarLedgerOps Γ k))
           (by rw [hlk]; exact routeLeafTDCol_cw LT.Tb (routeWL X) (EvenProg.scalarLedgerOps Γ k)) (routeLeafTDCol_eq
           LT.Tb (routeWL X) 𝐊𝐂𝐎) (by rw [hGl]; exact routeGlTD_tr X (routeTyping X)) htrPL
           (by rw [hGl]; exact fun P => routeLastCur_td X (routeWord_hmate X) (routeWord_hdual X) P) (fun N _ => hclL
           N) (𝐎𝐄 (List.ofFn z)) (𝐈𝐄 (List.ofFn z)) (fun off => by obtain ⟨_, _, hE₀⟩ := routeEnv_closed X d Cp finite
                                                                     x; exact routeEntry_hor X d Cp finite LT.env
                                                                     hleafFL x (List.ofFn z) hE₀ off) (routeEntry_hir
           X d Cp finite LT.env x (List.ofFn z)))) (hctx :=
               (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).2.1) (hfits :=
                      (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).2.2.1)
                      (hvals := (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).2.2.2.1)
                      (hsl := (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).2.2.2.2.1)
                      (hks := (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).2.2.2.2.2)
                      (hOr := fun off => noDupRef_routeOracleExt 𝐂₀ 𝐟 𝐜 (routeRail
      X) (routeTableSide X).table TT (HRX) (eraseDecorated (𝐏𝐟 x)) (𝐏𝐟 x) (𝐓𝐦𝐟 x) (fun m => (pairValue
      (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐨𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X))
      (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) m).left) (fun l => LT.leafFlagP.run l) (𝐜𝐟
      x) off) (hG := by rw [hGlL]; exact routeGlTD_tr X (routeTyping X)) (hlast :=
      by rw [hGlL]; exact routeLastCur_td X (routeWord_hmate X) (routeWord_hdual X) (𝐏𝐟 x)) (hfbC :=
      by rw_kernel hcupL; kernel_exact_at_goal (routeCupFbProgram_run X LT.Tb (EvenProg.scalarLedgerOps Γ k) 𝐊𝐂𝐎 LT.carries
           (routeLeafTD LT.Tb
           (routeWL X) 𝐊𝐂𝐎) 𝐥𝐨𝐓 ((routeTD X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
           (conj := starRingEnd (routeLetters X).K.K)) hF' (fun _ _ _ => none) (routeWord_hmate X) (routeWord_hdual X)
           (𝐏𝐟 x) (tdReading (𝐃₀𝐟 x (List.ofFn z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun h => (pairValue (routeSlotTwistR X).act
           (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE
           (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (𝐏𝐟 x) 𝔞 (routeKappaL TT XE (eraseDecorated (𝐏𝐟 x))
           (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x))))) (hfbA := by rw [hcapL]; kernel_exact_at_goal (routeCapFbProgram_run X LT.Tb
                                                          (EvenProg.scalarLedgerOps Γ k) 𝐊𝐂𝐎 LT.carries (routeLeafTD
                                                          LT.Tb (routeWL X) 𝐊𝐂𝐎) 𝐥𝐨𝐓 ((routeTD X (routeTyping
                                                          X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
                                                          (conj := starRingEnd (routeLetters X).K.K)) hF' (fun _ _ _
                                                          => none) (routeWord_hmate X) (routeWord_hdual X) (𝐏𝐟 x)
                                                          (tdReading (𝐃₀𝐟 x (List.ofFn z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun h =>
                                                          (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul
                                                          (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X))
                                                          (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x)
                                                          (List.ofFn z)) h).left) (𝐏𝐟 x) 𝔞 (routeKappaL TT XE
                                                          (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x)))))
      (hleafP := by rw [hleafPL]; exact routeLeafTDP_run LT.Tb (routeWL X) (EvenProg.scalarLedgerOps Γ k)) (hleafW :=
      by rw [hLKL]; exact routeLeafTDCol_cw LT.Tb (routeWL X) (EvenProg.scalarLedgerOps Γ k)) (hleafCol :=
      routeLeafTDCol_eq LT.Tb (routeWL X) 𝐊𝐂𝐎) (hcl := fun N _ => hclL N) (hcl0 := hclL 0) (htrP := htrPL) (hgate :=
      routeGateEPT_run X (EvenProg.scalarLedgerOps Γ k) LT.Pt) (hid := routeIdEPT_run X (EvenProg.scalarLedgerOps Γ k)
      LT.Pt) (hGw := plw_routeGateET_le X (EvenProg.scalarLedgerOps Γ k) LT.Pt) (hIw := pew_routeIdET_le X
      (EvenProg.scalarLedgerOps Γ k) LT.Pt) (hletP := fun _ _ _ _ => rfl) (hempP := fun _ _ _ => rfl) (hletW := fun l
      h s x => (EvenProg.cw_le_letWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE
      (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb) l h s
      x).trans (le_max_left _ _)) (hempW := fun ρ h s => (EvenProg.cw_le_emptyWB LT.Tb (EvenProg.scalarLedgerOps Γ k)
      (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X
      (routeTyping X)) LT.Tb) ρ h s).trans (le_max_right _ _)) (hrtP := fun s q v _ _ _ _ off ρ t τ _ =>
      rtFrProgram_encTyped (Tb := LT.Tb) (LB := EvenProg.scalarLedgerOps Γ k) (Gl := LT.Gl) (lo := (XX).letterOf) (tl := 𝐭𝐥)
      (loT := 𝐥𝐨𝐓) (P := 𝐏𝐟 x) (D₀ := 𝐃₀𝐟 x (List.ofFn z)) (untyped := 𝐮𝐧) (hcount := 𝐡𝐜𝐔) (vals := fun h =>
      (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X))
      (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (κ := routeKappaL TT XE
      (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x)) (hun := 𝐡𝐮𝐧) (hunlo := 𝐡𝐮𝐧𝐥𝐨) (hlo := routeWord_hlo X)
      (hdual := routeWord_hdual X) (hmate := routeWord_hmate X) (routeActsOnSortsR X) _ (fun g => copySlotConj_one _ _
      g) _ (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).1
      (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).2.1 5
      (EvenProg.rootAt q s) v off (ρ, 1, t) τ) (hislP := fun f g q v hs hisl off ρ τ =>
        routeRun_eq_of (by kernel_refl) (by kernel_refl) (by kernel_refl)
        ((routeIslPL_walk_routeCRWK (C := 𝐂₀) (TD := 𝐂) (f := 𝐟) (conj := 𝐜) (s := routePerm X)
      (vals := typedDecoVals (fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x)
          (liftLeaf TT (textLabelCode
      (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (𝐏𝐟 x) 𝔞
      (routeKappaL TT XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x))) (Ks := LT.env.Ks)
      (Os := 𝐎𝐄 (List.ofFn z))
      (D :=
      𝐃ᵢ) (railT := (routeRail X)) (Tb := LT.Tb) (LB := (EvenProg.scalarLedgerOps Γ k)) (Gl := LT.Gl) (d := (dX))
      (readers := (routeReaders X)) (hreaders := (HRX)) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (act := 𝔞) (Pt := LT.Pt) (Rd := LT.Rd)
      (code₀ := code₀') (locLP := (routeLocLP (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel)) (stripLP := (routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel)) (Cw := (probeFoldCL (routeTDatum X) LT.Pt (EvenProg.scalarLedgerOps Γ k) (HX) 0
      (EvenProg.progOutC (𝐁𝐊)) (EvenProg.progOutE (𝐁𝐊)) * 3 ^ probeFoldEL (routeTDatum X) LT.Pt
      (EvenProg.scalarLedgerOps Γ k) (HX) 0 (EvenProg.progOutC (𝐁𝐊)) (EvenProg.progOutE (𝐁𝐊)))) (ew :=
      (probeFoldEL (routeTDatum X) LT.Pt (EvenProg.scalarLedgerOps Γ k) (HX) 0 (EvenProg.progOutC (𝐁𝐊))
      (EvenProg.progOutE (𝐁𝐊)))) (hr := (readerCount_le_textLabelCount (routeTDatum X))) (code :=
      (textLabelCode (routeTDatum X))) (hrL := (routeReaders_le_textLabelCount X)) (wt := ((EvenProg.scalarLedgerOps Γ
      k).wt)) (Cons := ((TX).consTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X))
      𝔞 (routeReaders X))) (lift := (TX).σ) (ty := (fun w l => (TX).word w l)) (lmatL := ((TX).lmatTL (routeTD_laws X
      (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders X) (HRX) (routeMLs X))) (prowL
      := ((TX).prowTL (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeReaders
      X) (HRX) (routeMLs X))) (eS := (EvenProg.slotLBits (R₀X).letters (routeReaders X))) (sF := (𝐔𝐋)) (sD :=
          (𝐔𝐋)) (mat := (routeMat 𝐂₀ 𝐟 𝐜)) (A :=
      (routeTwist X (routeTyping X))) (ML := (routeMLs X)) (gl := (fun a Q => 𝐃ᵢ.gateLabelsL (act := 𝔞)
          (routeReaders X) (fun t
      => copySlotConj_apply_one _ _ t) a Q)) (loT := 𝐥𝐨𝐓) (hτ := (routeSlotTwistR X)) (P₁ := (𝐏𝐟 x)) (D₀ := (𝐃₀𝐟 x
      (List.ofFn z))) (hcount := 𝐡𝐜𝐔) (vz := (fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟
      x) (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn
      z)) h).left)) (κ := (routeKappaL TT XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x))) (hunlo := 𝐡𝐮𝐧𝐥𝐨)
      (hlo := (routeWord_hlo X)) (hS := (routeActsOnSortsR X)) (mate := (tablePerm_dual D DL DR C X.fixed X.finite))
      (c := (𝐜𝐟 x)) (P₀ := (𝐏𝐟 x)) (y := (List.ofFn z)) (b := (((routeEnvIn X d Cp finite LT.env).run (x, List.ofFn
      z)).2)) (e := routeEntryEnvL X d Cp finite code₀' LT x (List.ofFn z)) (he := ((envLP_run_congr LT.Tb
          (EvenProg.scalarLedgerOps Γ k) LT.Gl (TX) (textLabelCode
      (routeTDatum X)) 𝔞 code₀' rfl (CompileProg.nameLetterProgram (routeKeyData X (routeTyping X)).names)
          (routeLetter_val 𝐂₀)
      (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X)) (𝐜𝐟 x) (𝐏𝐟 x) (List.ofFn z)
      (((routeEnvIn X d Cp finite LT.env).run (x, List.ofFn z)).2)).trans
          (routeEntryEnvL_unfold X d Cp finite code₀' LT x (List.ofFn z)).symm))
      (htab := (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).1) (hB :=
      (by kernel_exact_at_goal ((letI := LT.env.instΛ; EvenProg.baseOK_of_envBase LT.env.Tb LT.env.Gl (textLabelCode
            (routeTDatum X))
      (routeEntry_envBase X d Cp finite LT.env hloP hKs x (List.ofFn z)))))) (hact :=
          (fun g => copySlotConj_one _ _ g)) (hlen := (fun w => letI := LT.env.instΛ;
      lens_typedAddr_of_baseOK (routeWord_hmate X) (routeWord_hdual X)
          ((letI := LT.env.instΛ; EvenProg.baseOK_of_envBase LT.env.Tb LT.env.Gl (textLabelCode (routeTDatum X))
      (routeEntry_envBase X d Cp finite LT.env hloP hKs x (List.ofFn z)))) w 1)) (hc :=
      (by obtain ⟨e₀, ps₀, h₀⟩ := routeEnv_closed X d Cp finite x; exact ⟨_, ps₀, (𝐃ᵢ.expandVars_keptTable (routeRail
            X) (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (hleafNodesL x)).trans h₀⟩)) (hwins :=
      (by rw [← hKK]; kernel_exact_at_goal ((congrArg (fun b => b.2.1) (routeEntryEnvL_base X d Cp finite code₀' LT x
        (List.ofFn z))).trans (routeEntry_wins X d Cp finite LT.env x (List.ofFn z))))) (hwords :=
      (word_eraseDecorated_typed (routeWord_hmate X) (routeWord_hdual X) (𝐏𝐟 x))) (hturns :=
          (fun off => by kernel_exact_at_goal (routeEntryEnvL_turns X d Cp finite code₀' LT hleafFL x
                           (List.ofFn z) off))) (hO := (fun off => noDupRef_routeOracleExt 𝐂₀ 𝐟 𝐜
      (routeRail X) (routeTableSide X).table TT (HRX) (eraseDecorated (𝐏𝐟 x)) (𝐏𝐟 x) (𝐓𝐦𝐟 x) (fun m => (pairValue
      (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐨𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X))
      (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) m).left) (fun l => LT.leafFlagP.run l) (𝐜𝐟
      x) off)) (hturnsS := (fun off => by kernel_exact_at_goal
                                            (routeEntryEnvL_turns X d Cp finite code₀' LT hleafFL x
                                                (List.ofFn z) off))) (hnLoc := (routeEntry_hnLoc X d Cp finite x
                                                    𝐃ᵢ.closeL 𝐃ᵢ.localL)) (hnLeaf :=
      (routeEntry_hnLeaf X d Cp finite x 𝐃ᵢ.leafL)) (hties := (routeEntry_hties X d Cp finite x)) (hnStrip :=
      (routeEntry_hnStrip X d Cp finite x 𝐃ᵢ.stripL)) (hlocL := (routeLocLP_run (routeTable X (routeTyping X))
          (routeTable X
      (routeTyping X)).islandLabel)) (hstripL := (routeStripLP_run (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel)) (isIslandC := (isIslandC (coreCloseL (routeIslandKinds X)))) (HOUT :=
      (rtOut (XX).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) (𝐏𝐟 x) (𝐃₀𝐟 x (List.ofFn z)) 𝐮𝐧 𝐡𝐜𝐔 (fun h => (pairValue
      (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X))
      (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (routeKappaL TT XE (eraseDecorated
      (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x)) 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (routeWord_hlo X) (routeWord_hdual X) (routeWord_hmate X)
      (routeActsOnSortsR X) (tdHoutLR (routeTD_laws X (routeTyping X)) (TX) (routeReaders X) (HRX) 𝐮𝐧 𝐡𝐮𝐧 𝔞
      (typedDecoProgram (TX) (XX).letterOf 𝐭𝐥 (𝐏𝐟 x)) (tdReading (𝐃₀𝐟 x (List.ofFn z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun h => (pairValue
      (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X))
      (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (𝐏𝐟 x) 𝔞 (routeKappaL TT XE
      (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x))) 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) (refCons_typed (TX) 𝐮𝐧
      (XX).letterOf 𝐭𝐥 (𝐏𝐟 x) (tdReading (𝐃₀𝐟 x (List.ofFn z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun h => (pairValue (routeSlotTwistR X).act
      (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE
      (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (𝐏𝐟 x) 𝔞 (routeKappaL TT XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟
      x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x))) (routeWord_hmate X) (routeWord_hdual X) (routeWord_hlo X) 𝐡𝐮𝐧𝐥𝐨) 𝐈𝐌 (routeDatumAt X
      (routeTyping X)).lo (routeTableSide X).table (eraseDecorated (𝐏𝐟 x)) 𝐊𝐂𝐎 (stateCl (routeTD X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (stateTrT (routeKeyData X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (routeTable X (routeTyping X)).transportLabel
      (readerCount_le_textLabelCount (routeTDatum X)) (couponOutLOf (TX) (routeReaders X) (HRX) 𝐮𝐧 𝐡𝐮𝐧 𝐈𝐌 𝐊𝐂𝐎)
      (textLabelCode (routeTDatum X)) (XX).letterOf (𝐏𝐟 x) 𝐃ᵢ.stripL (𝐎𝐄 (List.ofFn z)) (𝐈𝐄 (List.ofFn z))))) (hpf :=
      (routeEntry_hpf X d Cp finite x)) (hfit := (fun f' g q v _ _ off ρ τ => by kernel_exact_at_goal
                                                                                   (probeFitsL_routeR0 LT.Tb
      (EvenProg.scalarLedgerOps Γ k) LT.Gl (R₀X) (dX) (TX) (routeReaders X) (HRX) 𝐮𝐧 𝐡𝐮𝐧 𝔞 𝐂₀.lo 𝐭𝐥 𝐥𝐨𝐓
      (routeSlotTwistR X) (𝐏𝐟 x) (𝐃₀𝐟 x (List.ofFn z)) 𝐡𝐜𝐔 (fun h => (pairValue (routeSlotTwistR X).act
      (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE
      (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (routeKappaL TT XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟
      x) (𝐖𝐬𝐟 x) (𝐏𝐟 x)) 𝐡𝐮𝐧𝐥𝐨 (routeWord_hlo X) (routeWord_hdual X) (routeWord_hmate X) (routeActsOnSortsR X) LT.Pt
      code₀' (routeLocLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeStripLP
      (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) 0 _
          (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).2.1
                      (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).2.2.1
                      (𝐋𝐎𝐂 LT.Pt) (𝐋𝐅𝐇 LT.Pt) (𝐒𝐕𝐏 LT.Pt) (.comp f' g) q v off ρ
                      (outOL (textLabelCode (routeTDatum X)) 𝔞 (EvenProg.inPC (TX) (𝐂₀.routeExpansion 𝐟 𝐜
                          (routeRail X) 𝐃ᵢ.keptTable) (eraseDecorated (𝐏𝐟 x)))
                        (EvenProg.outPC (TX) (𝐂₀.routeExpansion 𝐟 𝐜 (routeRail X) 𝐃ᵢ.keptTable) (eraseDecorated
                            (𝐏𝐟 x))) (eraseDecorated (𝐏𝐟 x)) _
                        (rtOut (XX).letterOf 𝐭𝐥 𝐥𝐨𝐓 (routeSlotTwistR X) (𝐏𝐟 x) (𝐃₀𝐟 x (List.ofFn z)) 𝐮𝐧 𝐡𝐜𝐔
                            (fun h => (pairValue
      (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X))
      (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (routeKappaL TT XE (eraseDecorated
      (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x)) 𝐡𝐮𝐧 𝐡𝐮𝐧𝐥𝐨 (routeWord_hlo X) (routeWord_hdual X) (routeWord_hmate X)
      (routeActsOnSortsR X) (tdHoutLR (routeTD_laws X (routeTyping X)) (TX) (routeReaders X) (HRX) 𝐮𝐧 𝐡𝐮𝐧 𝔞
      (typedDecoProgram (TX) (XX).letterOf 𝐭𝐥 (𝐏𝐟 x)) (tdReading (𝐃₀𝐟 x (List.ofFn z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun h => (pairValue
      (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X))
      (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (𝐏𝐟 x) 𝔞 (routeKappaL TT XE
      (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x))) 𝐡𝐮𝐧𝐥𝐨 (routeActsOnSortsR X) (refCons_typed (TX) 𝐮𝐧
      (XX).letterOf 𝐭𝐥 (𝐏𝐟 x) (tdReading (𝐃₀𝐟 x (List.ofFn z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun h => (pairValue (routeSlotTwistR X).act
      (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE
      (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (𝐏𝐟 x) 𝔞 (routeKappaL TT XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟
      x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x))) (routeWord_hmate X) (routeWord_hdual X) (routeWord_hlo X) 𝐡𝐮𝐧𝐥𝐨) 𝐈𝐌 (routeDatumAt X
      (routeTyping X)).lo (routeTableSide X).table (eraseDecorated (𝐏𝐟 x)) 𝐊𝐂𝐎 (stateCl (routeTD X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (stateTrT (routeKeyData X (routeTyping X))
      (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (routeTable X (routeTyping X)).transportLabel
      (readerCount_le_textLabelCount (routeTDatum X)) (couponOutLOf (TX) (routeReaders X) (HRX) 𝐮𝐧 𝐡𝐮𝐧 𝐈𝐌 𝐊𝐂𝐎)
      (textLabelCode (routeTDatum X)) (XX).letterOf (𝐏𝐟 x) 𝐃ᵢ.stripL (𝐎𝐄 (List.ofFn z)) (𝐈𝐄 (List.ofFn z))))
          (.comp f' g) (EvenProg.yseg (List.ofFn z) v (.comp f' g)) off ρ τ))))
      f g q v hs hisl off ρ τ))) (hCw := rfl) (hew := rfl)
          (hturns := fun off => ⟨off, routeEntryEnvL_turns X d Cp finite code₀' LT hleafFL x (List.ofFn z) off⟩)
              (hturnsE := routeEntryEnvL_turns X d Cp finite code₀' LT hleafFL x (List.ofFn z))
                  (hbank := fun c {_E} {_ps}
      hE y off ρ h s σ hf ℓ tu tv eu ev col hc hk htv => hinLinesL ρ _ ℓ h s tu tv eu ev col hc hk
      (LiftedLetters.isLine_of_mem_selWord _ _ _ tv (fun a ha l => (flowLI_line (hE := hE) (hf := hf)).2 a
      (by rw [← ev]; kernel_exact_at_goal ((ha))) l) _) htv) (hCwB := fun c y off ρ h s σ hw hC _ =>
      ⟨expandVars_datumExpansionAt_of_capOff _ _ _ _ _ hw (fun q hq => (blocksFit_word _ _ _ hw hC.1.2.1).2.1 q hq),
      fun l a b hc _ _ hE' => by subst hc; exact routeTable_transportFacts X _ (NodesFitB.here _ _ _ _ _ _ hC.1.1).2.2
                                   hE', ⟨hw, y, h, s, σ, hC⟩⟩) (ho := routeEntry_ho X d Cp finite (routeCarry X)
      (coreCloseL (routeIslandKinds X)) x (routeFinal_recipeOI X d Cp finite x)) (hocc := rfl) (hQn := fun _ _ _ _ hq
      => let ⟨E', ps', hE', _⟩ := hq.1.1.1; ⟨E', ps', hE'⟩) (hQo := fun _ _ _ _ hq => let ⟨E', ps', hE', _⟩ :=
      hq.1.1.1; ⟨E', ps', hE'⟩) (hmI := fun j => Finset.le_sup (f := fun j => ((R₀X).signature.input j).length)
      (Finset.mem_univ j)) (hrdP := rfl) (hrdOP := rfl) (hlay := routeEntry_layersLE X d Cp finite x) (hntT := fun l a
      b _ _ _ off ρ _ hC => (show l ≠ (routeTable X (routeTyping X)).transportLabel ∧ _ from (NodesFit.here _ _ _ off
      ρ hC.1).2.1).1) (stripLP := routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) (stripOP := stripOP (R₀ := R₀X) LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (dX) (TX)
      (routeReaders X) (HRX) 𝐮𝐧 𝐡𝐮𝐧 (max 𝐃ᵢ.K (((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries)).foldr (fun y m => max m (max
      y.2.1.length y.2.2.length)) 0))) (kfOP := kfOP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (dX) (TX)
      (routeReaders X) (HRX) 𝐮𝐧 𝐡𝐮𝐧 (⟨𝐥𝐨𝐓, fun _ a => ⟨0, (𝐡𝐮𝐧 a) ▸ 𝐡𝐩 (𝐮𝐧 a)⟩, fun _ => 1⟩ : DecoReading (routeTDatum
      X)) 𝐈𝐌 (routeDatumAt X (routeTyping X)).lo 𝐭𝐥 (routeTableSide X).table 𝐊𝐂𝐎 (readerCount_le_textLabelCount
      (routeTDatum X)) (𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries) (𝐃ᵢ.keyK (routeRail X)) ((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries).foldr (fun
      y m => max m ((((routeTableSide X).table y.1 y.2.1 y.2.2).map fun e => (readSlots e).length).getD 0)) 0)
      (𝐃ᵢ.keyK (routeRail X))) (hstripLP := routeStripLP_run (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) (htabP := by kernel_refl) (hstripOT := fun l a b q v hs off ρ t τ hC hl => by
        have hq := NodesFit.here _ _ _ off ρ hC.1
        obtain ⟨e₀, he₀, -⟩ := routeQt_table _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq.1.1
        have hU := routeTableSide_untwisted X l _ _ e₀ he₀
        obtain ⟨j, bb, g, g', hSV, hW⟩ := (hq.2.2 (by trivial)).2 (by rw [← coreStripL_routeCoreOf X]; exact hl)
        obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp (routeQt_slotLabels_isSome (hreaders := HRX) (I := 𝐈𝐌) (hA1 :=
            (routeTwist_laws X (routeTyping X)).one) (hact := fun g => copySlotConj_one _ _ g) (hwp := fun _ _ => rfl)
            (h := hq.1.1) (e := e₀) (hU := hU) (he := he₀) ..)
        have hw := hC.2 (expandVars_table_of (X := XE) (ws := eraseDecorated (𝐏𝐟 x)) he₀)
        have hh := (routeStripOP_run (X := X) (hB1 := (routeTwist_laws X (routeTyping X)).one) (M := routeML X)
            (hlineOld :=
            routeML_lineOld X) (final := fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (hwf := fun x =>
            (routeFinal_terminal X d Cp finite x).wellFormed.recipes) (typed := routeFinal_typed X d Cp finite)
            (shapes := route_shapes_at X d Cp finite) (I := 𝐈𝐌) (readers := routeReaders X) (hreaders := HRX) (un := 𝐮𝐧)
            (hun := 𝐡𝐮𝐧) (hpos := routeTD_readerCount_pos X (routeML X)) (hunlo := 𝐡𝐮𝐧𝐥𝐨) (Tb := LT.Tb) (LB :=
            (EvenProg.scalarLedgerOps Γ k)) (Gl := LT.Gl) (d := dX) (KI := (max 𝐃ᵢ.K (((𝐃ᵢ.locals ++
            𝐃ᵢ.leafEntries)).foldr (fun y m => max m (max y.2.1.length y.2.2.length)) 0))) (hKI := le_max_left _ _)
            (hr := readerCount_le_textLabelCount (routeTDatum X)) (Or := 𝐎𝐄 (List.ofFn z))
                (en := routeEntryEnvL X d Cp finite code₀' LT x (List.ofFn z)) (hctx :=
            (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).2.1)
                            (hfits := (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x
                                (List.ofFn z)).2.2.1) (hsl :=
            (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).2.2.2.2.1) (hks :=
                (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).2.2.2.2.2) (htab :=
            ((routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).1))
                            (hl := hl) (he₀ := he₀) (hU := hU) (hW := hW) (t := 5)
            (p := EvenProg.rootAt q (CExpr.table (S := (R₀X).signature) l a b)) (yv := v) (off := off)
                (hturns := routeEntryEnvL_turns X d Cp finite code₀' LT hleafFL x (List.ofFn z) off) (hSV := hSV)
                    (ρ := ρ) (t' := t) (hSO :=
            (hq.1.2 (by trivial)) l a b rfl hl hq.2.1.1 _ hW) (hℓ := hℓ) (σ := _) (hσ := Subtype.property _) (hin :=
            (letters_rtR (T := TX) (readers := routeReaders X) (hreaders := HRX) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (act := 𝔞)
            (PT := (typedDecoProgram (TX) (XX).letterOf 𝐭𝐥 (𝐏𝐟 x))) (DT := (tdReading (𝐃₀𝐟 x (List.ofFn z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔
            (fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode
            (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (𝐏𝐟 x) 𝔞
            (routeKappaL TT XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x)))) (hunlo := 𝐡𝐮𝐧𝐥𝐨) (hS :=
            routeActsOnSortsR X) (hcons := (refCons_typed (TX) 𝐮𝐧 (XX).letterOf 𝐭𝐥 (𝐏𝐟 x) (tdReading (𝐃₀𝐟 x (List.ofFn
            z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT
            (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z))
            h).left) (𝐏𝐟 x) 𝔞 (routeKappaL TT XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x)))
            (routeWord_hmate X) (routeWord_hdual X) (routeWord_hlo X) 𝐡𝐮𝐧𝐥𝐨)) (lo := (XX).letterOf) (P := 𝐏𝐟 x) (fun g
            => copySlotConj_one _ _ g) (letters_den_retypeRef (T := TT) (lo := (XX).letterOf) (tl := 𝐭𝐥)
                (loT := 𝐥𝐨𝐓) (P := 𝐏𝐟
            x) (D₀ := 𝐃₀𝐟 x (List.ofFn z)) (untyped := 𝐮𝐧) (hcount := 𝐡𝐜𝐔) (vals := (fun h => (pairValue
            (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X))
            (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left)) (κ := (routeKappaL TT XE
            (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x))) (hun := 𝐡𝐮𝐧)
                (hunlo := fun l a => by kernel_exact_at_goal 𝐡𝐮𝐧𝐥𝐨 l a) (hlo :=
            routeWord_hlo X) (hdual := routeWord_hdual X) (hmate := routeWord_hmate X)) ρ τ).trans ((congrArg (fun w
            => (TX).word w (leftLift (TX).σ w ρ)) hw).trans (𝐃ᵢ.word_strip_input hl he₀ ρ))))
        kernel_exact_at_goal hh) (hkfOT := fun l a b q v
            hs off ρ t τ hC hl => kfOP_run_walk (Tb := LT.Tb) (LB := (EvenProg.scalarLedgerOps Γ k)) (Gl := LT.Gl) (d
            := dX) (T := TX) (readers := routeReaders X) (hreaders := HRX) (un := 𝐮𝐧) (hun := 𝐡𝐮𝐧) (I := 𝐈𝐌) (lo₀ :=
            (routeDatumAt X (routeTyping X)).lo) (tl := 𝐭𝐥) (table₀ := (routeTableSide X).table) (couponOut := 𝐊𝐂𝐎)
            (hr := readerCount_le_textLabelCount (routeTDatum X)) (KFE := 𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries) (Kw := 𝐃ᵢ.keyK
            (routeRail X)) (KT := ((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries).foldr (fun y m => max m ((((routeTableSide X).table
            y.1 y.2.1 y.2.2).map fun e => (readSlots e).length).getD 0)) 0)) (KI := 𝐃ᵢ.keyK (routeRail X)) (act := 𝔞)
            (PT := (typedDecoProgram (TX) (XX).letterOf 𝐭𝐥 (𝐏𝐟 x))) (DT := (tdReading (𝐃₀𝐟 x (List.ofFn z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔
            (fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode
            (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left) (𝐏𝐟 x) 𝔞
            (routeKappaL TT XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x)))) (hunlo := 𝐡𝐮𝐧𝐥𝐨) (hS :=
            routeActsOnSortsR X) (hcons := (refCons_typed (TX) 𝐮𝐧 (XX).letterOf 𝐭𝐥 (𝐏𝐟 x) (tdReading (𝐃₀𝐟 x (List.ofFn
            z)) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun h => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT
            (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z))
            h).left) (𝐏𝐟 x) 𝔞 (routeKappaL TT XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x)))
            (routeWord_hmate X) (routeWord_hdual X) (routeWord_hlo X) 𝐡𝐮𝐧𝐥𝐨)) (xl := (XX).letterOf) (P := 𝐏𝐟 x) (hd₀
            := (routeDatumAt X (routeTyping X)).lo_dual_datum) (rail := routeRail X) (DT₀ := (⟨𝐥𝐨𝐓, fun _ a => ⟨0,
            (𝐡𝐮𝐧 a) ▸ 𝐡𝐩 (𝐮𝐧 a)⟩, fun _ => 1⟩ : DecoReading (routeTDatum X))) (hDT := rfl) (hlo := routeWord_hlo X)
            (hmate := routeWord_hmate X) (hdual := routeWord_hdual X) (hKI := le_refl _) (hact1 := fun g =>
            copySlotConj_one _ _ g) (hrtL := (letters_den_retypeRef (T := TT) (lo := (XX).letterOf) (tl := 𝐭𝐥)
                (loT := 𝐥𝐨𝐓) (P
            := 𝐏𝐟 x) (D₀ := 𝐃₀𝐟 x (List.ofFn z)) (untyped := 𝐮𝐧) (hcount := 𝐡𝐜𝐔) (vals := (fun h => (pairValue
            (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X))
            (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left)) (κ := (routeKappaL TT XE
            (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x))) (hun := 𝐡𝐮𝐧)
                (hunlo := fun l a => by kernel_exact_at_goal 𝐡𝐮𝐧𝐥𝐨 l a) (hlo :=
            routeWord_hlo X) (hdual := routeWord_hdual X) (hmate := routeWord_hmate X))) (Or := 𝐎𝐄 (List.ofFn z))
                (c := 𝐜𝐟 x) (e := routeEntryEnvL X d Cp finite code₀' LT x (List.ofFn z))
            (hc := routeEntryEnvL_tokens X d Cp finite code₀' LT x (List.ofFn z)) (hwins :=
            by rw [← hKK]; kernel_exact_at_goal ((congrArg (fun b => b.2.1)
                 (routeEntryEnvL_base X d Cp finite code₀' LT x
        (List.ofFn z))).trans (routeEntry_wins X d Cp finite LT.env x (List.ofFn z)))) (hwords :=
            word_eraseDecorated_typed (routeWord_hmate X) (routeWord_hdual X) (𝐏𝐟 x)) (hctx :=
                (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).2.1)
                            (hfits := (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x
                                (List.ofFn z)).2.2.1) (hsl :=
            (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).2.2.2.2.1) (hks :=
                (routeEntryEnvFactsL X d Cp finite code₀' LT hloP hKs x (List.ofFn z)).2.2.2.2.2)
                    (hturns := routeEntryEnvL_turns X d Cp finite code₀' LT hleafFL x (List.ofFn z)) (hOr := (fun off =>
            noDupRef_routeOracleExt 𝐂₀ 𝐟 𝐜 (routeRail X) (routeTableSide X).table TT (HRX) (eraseDecorated (𝐏𝐟 x)) (𝐏𝐟
            x) (𝐓𝐦𝐟 x) (fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (𝐖𝐨𝐟 x) (liftLeaf TT
            (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z))
            m).left) (fun l => LT.leafFlagP.run l) (𝐜𝐟 x) off)) (hdw := 𝐃ᵢ.datumWords) (stripL := 𝐃ᵢ.stripL) (Qo :=
            (fun s y off ρ => (𝐐𝐄 (List.ofFn z)) s y off ρ ∧ CoreTab (coreCloseL (routeIslandKinds X)) (coreLocalL
            (routeIslandKinds X)) (coreStripL (routeIslandKinds X)) (coreLeafL (routeIslandKinds X)) 𝐃ᵢ.Zs
            (eraseDecorated (𝐏𝐟 x)) (routeTable X (routeTyping X)).transportLabel s ∧ (IsWordNode s → (fun g σ =>
            StripPairW (eraseDecorated (𝐏𝐟 x)) (routeStripL X) g (DecoSel.den 𝐏𝐓 (𝐃𝐓 (List.ofFn z)) σ) ∧ (StripRefAt
            (eraseDecorated (𝐏𝐟 x)) 𝐏𝐓 (fun y => 𝐮𝐧 ((𝐃𝐓 (List.ofFn z)).lo y)) (routeStripL X) 𝐃ᵢ.stripOf) g σ) s ((𝐎𝐄
            (List.ofFn z)) off)))) (ys := List.ofFn z) (hQ := fun _ _ _ _ _ _ hq hl' => 𝐃ᵢ.kfEntry_of_routeQt hq.1.1
            hq.2.1 hl' (routeRail X) (fun y hy => length_coreLeafEntries _ _ y hy)) l a b q v hs off ρ t τ
            (NodesFit.here _ _ _ off ρ hC.1) hC.2 hl)
      (hislLeaf := fun s hs => by
        cases s <;> first | rfl | exact False.elim hs)

/-- **The data of an entry of the route on a ledger at a tuple of the domain**, from its premises
(`RouteEntryTupleOpen.data`). -/
def routeEntryTupDataAt (ET : RouteEnvTables X) {d₀' : ℕ} (code₀' : (R₀X).Perms ↪ Fin d₀')
    (Γ : Type) [CommGroup Γ]
    [Fintype (CommGroup.torsion Γ)] (k : ℕ) (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (LT : RouteEntryLedgerTables X Γ k val)
    (s₀ : Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a))
    (hF' : ∀ a, Forced (routeTDatum X) (routeTD_laws X (routeTyping X)) (letterCapOf (𝐥𝐨𝐓) ((routeTD X (routeTyping
      X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) a))
    (c₀ : Fin (routeML X).blocks)
    (zstarProgram : Program (Input D × List (Fin (dX))) Bool (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding
      (dX)))) BB)
    (offZ : ∀ (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ}, CExpr.expandVars (XX) (WSOF x) (COF x) =
      some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin (dX), (routeDomPAt X d Cp finite).run (x, List.ofFn z) = true
      → zstarProgram.run (x, List.ofFn z) = false → ∑ ℓ, (if Agrees (textLabelCode (routeTDatum X))
      (routeReaders_le_textLabelCount X) E ℓ ps (List.ofFn z) then RECOF E ℓ else 0) = 0)
    (hc₀ : ∀ c, c ≠ c₀ → (routeTDatum X).readOf ((routeML X).blockUnit c) = 0)
    (hloP : ∀ a, LT.loProgram.run a = (routeEx X).letterOf a)
    (hKs : 1 ≤ LT.Ks)
    (hidBank : ∀ (g₁ : (routeTDatum X).Perms) (t₁ : HX) (g₂ : (routeTDatum X).Perms) (t₂ : HX) (x₀ z₀ x z : (routeML
      X).UnitIdx) (μ : (routeLetters X).K.K), InRowBank LT.Tb.rep (μ • (routeML X).fullBankVecM (storedList
      (routeTDatum X) (routeTwist X (routeTyping X)) g₁ t₁) (storedList (routeTDatum X) (routeTwist X (routeTyping X))
      g₂ t₂) x₀ z₀ x z))
    (hidValL : ∀ (l : HX) (h : (routeTDatum X).Perms) (s : HX) (x : Σ a : Fin (R₀X).letters, Fin ((routeReaders X) a))
      (c₁ : Fin (routeML X).blocks) (c : (routeLetters X).K.K) (r : Fin LT.Tb.n), c ≠ 0 → (routeWL X).idRowL (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeML_size_pos X) l h
      s [x] c₁ = c • LT.Tb.rep r → ∃ g : ScalarLedger Γ k, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) =
      c)
    (hidValE : ∀ (l : HX) (h : (routeTDatum X).Perms) (s : HX) (c₁ : Fin (routeML X).blocks) (c : (routeLetters X).K.K)
      (r : Fin LT.Tb.n), c ≠ 0 → (routeWL X).idRowL (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜)
      (routeTwist X (routeTyping X)) (routeML_size_pos X) l h s [] c₁ = c • LT.Tb.rep r → ∃ g : ScalarLedger Γ k,
      ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
    (hrepL : ∀ (k : Fin ((R₀X)).signature.coupons) (g : (routeTDatum X).Perms) (ρ : ((HX))) (h : (routeTDatum X).Perms)
      (s : ((HX))) (tu : List (Σ a : Fin ((R₀X)).letters, Fin (((routeReaders X)) a))) (col : Fin (routeML X).blocks)
      (eu : tu.map Sigma.fst = ((R₀X)).signature.input k) (ev : (EvenProg.occOutL ((TX)).σ (((TX)).moveSel
      ((routeReaders X)) ((HRX))) (((TX)).outSelL ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X))
      ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎)))) k g ρ h tu).map Sigma.fst = ((R₀X)).signature.output k), routeOccOK
      (routeML X) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
      ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞)) k g ρ h s tu → ∃ r : ((LT.Tb)).Entry,
      ((LT.Tb)).Represents r (((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜)
      ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g h s tu
      (EvenProg.occOutL ((TX)).σ (((TX)).moveSel ((routeReaders X)) ((HRX))) (((TX)).outSelL ((routeReaders X))
      ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎)))) k g ρ h tu) eu ev col))
    (hrepRL : ∀ (k : Fin ((R₀X)).signature.coupons) (ls : List (Fin ((R₀X)).letters)) (hv : ls =
      ((R₀X)).signature.output k) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms ((routeReaders
      X)) (occReadExpr (S := ((R₀X)).signature) k ls hv)) (ρ : ((HX))) (tu : TSel ((routeReaders X))) (col : Fin
      (routeML X).blocks) (eu : tu.map Sigma.fst = ((R₀X)).signature.input k) (ev : (((TX)).outSelL ((routeReaders X))
      ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ρ (occReadExpr k ls hv) ℓ
      tu).map Sigma.fst = ls), routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞)) k ls hv ℓ ρ tu → ∃ r : ((LT.Tb)).Entry, ((LT.Tb)).Represents r (((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ
      (occReadExpr k ls hv) ℓ 1 1 tu (((TX)).outSelL ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ρ (occReadExpr k ls hv) ℓ tu) eu ev col))
    (hKK : LT.K = 𝐃ᵢ.keyK (routeRail X))
    (hleafNodesL : ∀ x : Input D, LeafNodesAt 𝐃ᵢ.leafL 𝐃ᵢ.Zs (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x))
    (hleafFL : ∀ l, LT.leafFlagP.run l = leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) l)
    (hleafPL : LT.leafP = routeLeafTDP LT.Tb (routeWL X) (EvenProg.scalarLedgerOps Γ k))
    (hLKL : LT.LK = routeLeafTDLK LT.Tb (routeWL X) (EvenProg.scalarLedgerOps Γ k))
    (hGlL : LT.Gl = routeGlTD X (routeTyping X))
    (hclL : ∀ N, LT.clP.run N = (stateCl (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD
      X) (routeM₀ X)) N)
    (htrPL : ∀ a N, LT.trProgram.run (a, N) = (stateTrT (routeKeyData X (routeTyping X)) (tablePerm D DL DR C X.fixed
      X.finite) (RouteCurTD X) (routeM₀ X)) a N)
    (hcupL : LT.cupFbP = routeCupFbProgram X LT.Tb (EvenProg.scalarLedgerOps Γ k) 𝐊𝐂𝐎 LT.carries (routeLeafTD LT.Tb (routeWL
      X) 𝐊𝐂𝐎) 𝐥𝐨𝐓 ((routeTD X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj :=
      starRingEnd (routeLetters X).K.K)) (fun _ _ _ => none))
    (hcapL : LT.capFbP = routeCapFbProgram X LT.Tb (EvenProg.scalarLedgerOps Γ k) 𝐊𝐂𝐎 LT.carries (routeLeafTD LT.Tb (routeWL
      X) 𝐊𝐂𝐎) 𝐥𝐨𝐓 ((routeTD X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj :=
      starRingEnd (routeLetters X).K.K)) hF' (fun _ _ _ => none))
    (htrFbL : LT.trFbP = EvenProg.trTablePS (stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed
      X.finite)) (stateCl (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀
      X)) (stateTrT (routeKeyData X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀
      X)) (stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed
      X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (RouteCurTD X) (routeM₀ X)) (routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) (routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) LT.Tb 𝐊𝐂𝐎 LT.carries (routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)
      (EvenProg.scalarLedgerOps Γ k) ((routeTypedLetterTable (routeKeyData X (routeTyping X)).names (routePerm
      X)).flatten) LT.Gl)
    (hFbWL : LT.FbW = fbWTyped (RT := routeTDatum X) (laws := routeTD_laws X (routeTyping X)) (M := routeML X)
      ((routeTypedLetterTable (routeKeyData X (routeTyping X)).names (routePerm X)).flatten)
      𝐥𝐨𝐓 ((routeTD X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd
      (routeLetters X).K.K)) hF' (fun _ _ _ => none) (stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C
      X.fixed X.finite)) (stateCl (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X)
      (routeM₀ X)) (stateTrT (routeKeyData X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X)
      (routeM₀ X)) (stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C
      X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K) (RouteCurTD X) (routeM₀ X)) (routeTpTD_input X (routeTyping X) (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K)) (routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) LT.Tb 𝐊𝐂𝐎 LT.carries (routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)
      (EvenProg.scalarLedgerOps Γ k) LT.Gl)
    (hPtL : 𝐃ᵢ.KeptProbeHypsL (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X)
      (𝐃ᵢ.keyK (routeRail X)) LT.Pt (EvenProg.scalarLedgerOps Γ k).wt (hreaders := HRX) (act := 𝔞))
    (hcarriesL : LT.carries = typedCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
    (hleafPay : ∀ c ∈ routeLeafTDScales (routeWL X) (routeML_size_pos X) LT.Tb.rep, ∃ g : ScalarLedger Γ k, ((val g :
      (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
    (hreadL : ∀ x c' (r : Fin LT.Pt.n), InLines LT.Tb.rep ((routeML X).readRow (routeML_size_pos X) [x] rfl c'
      (LT.Pt.rep r)))
    (hbankTL : ∀ {u v : List (Fin (routeTDatum X).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (routeTDatum
      X).signature u v) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum
      X).readerCount e) (h : (routeTDatum X).Perms) (su sv : SelWord (routeTDatum X)) (eu : su.letters = u) (ev :
      sv.letters = v) (c : Fin (routeML X).blocks), (routeTDatum X).ConsistentNode (routeTD_laws X (routeTyping X)) e
      ℓ → KeepsSel (routeTD_laws X (routeTyping X)) ((𝐊𝐂𝐎)) e → LineExpr (routeML X) e → sv = outSel ((𝐊𝐂𝐎)) e ℓ
      (SelWord.move h su) → InLines ((LT.Tb)).rep (((routeWL X)).fullRowOf (routeML_size_pos X) e ℓ h su sv eu ev c))
    (hinLinesL : ∀ (ρ : HX) {u v : List (Fin (R₀X).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (R₀X).signature u
      v) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeReaders X) e) (h : (routeTDatum
      X).Perms) (s : HX) (tu tv : TSel (routeReaders X)) (eu : tu.letters = u) (ev : tv.letters = v) (c : Fin (routeML
      X).blocks), (routeTDatum X).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TX).dim (TX).σ ((TX).passage
      (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) ρ e ℓ →
      (TX).KeepsSelL (routeReaders X) (HRX) (couponOutLOf (TX) (routeReaders X) (HRX) (𝐮𝐧) (𝐡𝐮𝐧) (𝐈𝐌) (𝐊𝐂𝐎))
      (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 e → (∀ x ∈ (TX).selWord
      (routeReaders X) (HRX) tv (leftLift (TX).σ v ρ), (routeML X).isLine x.1) → tv = (TX).outSelL (routeReaders X)
      (HRX) (couponOutLOf (TX) (routeReaders X) (HRX) (𝐮𝐧) (𝐡𝐮𝐧) (𝐈𝐌) (𝐊𝐂𝐎)) ρ e ℓ ((TX).moveSel (routeReaders X)
      (HRX) h (leftLift (TX).σ u ρ) tu) → InLines LT.Tb.rep ((routeWL X).fullRowOfL (TX) (routeReaders X) (HRX)
      (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c))
    (hcovGL : ∀ E, (∃ i, (routeGateFam (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (routePerm X)
      (routeTypedCouponsOf X (routeTyping X)) 𝐟 𝐜 (tablePerm_dual D DL DR C X.fixed X.finite) (routeCur_perm X
      (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)) i = E) → ∀ (ℓ :
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum X).readerCount E.2.2) (h :
      (routeTDatum X).Perms), ∃ a, LT.Pt.lrep a = (routeMLs X).lmat E.2.2 ℓ h ∧ LT.Pt.lout a = E.2.1)
    (hcovIL : ∀ (x : Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) (t : (routeTDatum X).Perms)
      (c : Fin (routeML X).blocks), ∃ e : LT.Pt.Entry, LT.Pt.Represents e ((routeMLs X).prow
      (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c))
    (hprowBL : ∀ {u v : List (Fin (routeTDatum X).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (routeTDatum
      X).signature u v) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum
      X).readerCount e), u.length ≤ 3 → (routeTDatum X).ConsistentNode (routeTD_laws X (routeTyping X)) e ℓ → ∀ (h :
      (routeTDatum X).Perms) (sv : SelWord (routeTDatum X)) (ev : sv.letters = v), (∀ s ∈ sv, (routeML X).isLine s.1)
      → ∀ c : Fin (routeML X).blocks, InLinesP LT.Pt.rep ((routeMLs X).prow e ℓ h sv ev c))
    (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (XX) (WSOF x) (COF x) = some (⟨[], [], E⟩, ps)) (z : Fin ps.length → Fin (dX))
    (hd : (routeDomPAt X d Cp finite).run (x, List.ofFn z) = true)
    (O : RouteEntryTupOpenAt X d Cp finite ET code₀' Γ k val LT s₀ hF' c₀ zstarProgram offZ hc₀ hloP hKs hidBank hidValL
        hidValE hrepL hrepRL hKK hleafNodesL hleafFL hleafPL hLKL hGlL hclL htrPL hcupL hcapL htrFbL hFbWL hPtL
            hcarriesL hleafPay hreadL hbankTL hinLinesL hcovGL hcovIL hprowBL x hE z hd) :=
  tuple_data% O

set_option maxHeartbeats 2000000 in
/-- **The premises of the data of an entry of the route on a ledger** (Lemmas 14.36 and 14.37): at the final states
of the replay of the design of the route and the tables `LT` of the ledger, the fields of `RouteEntryLedgerData`
that are not data of the route or of the tables, the test of the carried positions and the vanishing of the lifted
record off them (`zstarProgram`, `offZ`), the block `c₀` of the reading (`hc₀`), the letter program, the slot bound and
the bound of the keys of the tables (`hloP`, `hKs`, `hKK`), the leaf nodes of the expressions of the walks
(`hleafNodesL`), the leaf flags and the carrying coupons of the tables (`hleafFL`, `hcarriesL`), the payments of the
scales of the leaves and the read rows of the probe tables in the lines (`hleafPay`, `hreadL`), the rows of the
leaves in the lines (`hbankTL`), the full rows of the reached nodes in the lines (`hinLinesL`), the gates and
identities of the probe tables and their rows at short inputs in the lines (`hcovGL`, `hcovIL`, `hprowBL`); the word
nodes have their expansions over the datum, and their table entries are transports, untwisted line expressions
(`routeTable_transportFacts`), the programs of the leaves, the currents, the transports and the fallbacks of the
tables, which are those of the route (`hleafPL`, `hLKL`, `hGlL`, `hclL`, `htrPL`, `hcupL`, `hcapL`, `htrFbL`,
`hFbWL`), the hypotheses of the probes of the kept island data on the probe tables (`hPtL`), the banks and values of
the rows of the identities (`hidBank`, `hidValL`, `hidValE`), the representatives of the rows of the coupons and of
the occurrences read by layers of readers (`hrepL`, `hrepRL`), on which the table of the occurrences is built for
inputs up to the longest input word of a coupon, and at every tuple of the domain the premises of the data of an
entry there (`RouteEntryTupleOpen`; `tup`), at the walk of the input, and at the tuples whose positions are carried
the inputs of the walk at their oracle words (`hrootInL`). -/
structure RouteEntryLedgerOpen (ET : RouteEnvTables X) {d₀' : ℕ} (code₀' : (R₀X).Perms ↪ Fin d₀')
    (Γ : Type) [CommGroup Γ]
    [Fintype (CommGroup.torsion Γ)] (k : ℕ) (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (LT : RouteEntryLedgerTables X Γ k val) : Type 1 where
  (s₀ : Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a))
  (hF' : ∀ a, Forced (routeTDatum X) (routeTD_laws X (routeTyping X)) (letterCapOf (𝐥𝐨𝐓) ((routeTD X (routeTyping
      X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) a))
  (c₀ : Fin (routeML X).blocks)
  (zstarProgram : Program (Input D × List (Fin (dX))) Bool (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding
      (dX)))) BB)
  (offZ : ∀ (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ}, CExpr.expandVars (XX) (WSOF x) (COF x) =
      some (⟨[], [], E⟩, ps) → ∀ z : Fin ps.length → Fin (dX), (routeDomPAt X d Cp finite).run (x, List.ofFn z) = true
      → zstarProgram.run (x, List.ofFn z) = false → ∑ ℓ, (if Agrees (textLabelCode (routeTDatum X))
      (routeReaders_le_textLabelCount X) E ℓ ps (List.ofFn z) then RECOF E ℓ else 0) = 0)
  (hc₀ : ∀ c, c ≠ c₀ → (routeTDatum X).readOf ((routeML X).blockUnit c) = 0)
  (hloP : ∀ a, LT.loProgram.run a = (routeEx X).letterOf a)
  (hKs : 1 ≤ LT.Ks)
  (hidBank : ∀ (g₁ : (routeTDatum X).Perms) (t₁ : HX) (g₂ : (routeTDatum X).Perms) (t₂ : HX) (x₀ z₀ x z : (routeML
      X).UnitIdx) (μ : (routeLetters X).K.K), InRowBank LT.Tb.rep (μ • (routeML X).fullBankVecM (storedList
      (routeTDatum X) (routeTwist X (routeTyping X)) g₁ t₁) (storedList (routeTDatum X) (routeTwist X (routeTyping X))
      g₂ t₂) x₀ z₀ x z))
  (hidValL : ∀ (l : HX) (h : (routeTDatum X).Perms) (s : HX) (x : Σ a : Fin (R₀X).letters, Fin ((routeReaders X) a))
      (c₁ : Fin (routeML X).blocks) (c : (routeLetters X).K.K) (r : Fin LT.Tb.n), c ≠ 0 → (routeWL X).idRowL (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeML_size_pos X) l h
      s [x] c₁ = c • LT.Tb.rep r → ∃ g : ScalarLedger Γ k, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) =
      c)
  (hidValE : ∀ (l : HX) (h : (routeTDatum X).Perms) (s : HX) (c₁ : Fin (routeML X).blocks) (c : (routeLetters X).K.K)
      (r : Fin LT.Tb.n), c ≠ 0 → (routeWL X).idRowL (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜)
      (routeTwist X (routeTyping X)) (routeML_size_pos X) l h s [] c₁ = c • LT.Tb.rep r → ∃ g : ScalarLedger Γ k,
      ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  (hrepL : ∀ (k : Fin ((R₀X)).signature.coupons) (g : (routeTDatum X).Perms) (ρ : ((HX))) (h : (routeTDatum X).Perms)
      (s : ((HX))) (tu : List (Σ a : Fin ((R₀X)).letters, Fin (((routeReaders X)) a))) (col : Fin (routeML X).blocks)
      (eu : tu.map Sigma.fst = ((R₀X)).signature.input k) (ev : (EvenProg.occOutL ((TX)).σ (((TX)).moveSel
      ((routeReaders X)) ((HRX))) (((TX)).outSelL ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X))
      ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎)))) k g ρ h tu).map Sigma.fst = ((R₀X)).signature.output k), routeOccOK
      (routeML X) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
      ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞)) k g ρ h s tu → ∃ r : ((LT.Tb)).Entry,
      ((LT.Tb)).Represents r (((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜)
      ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g h s tu
      (EvenProg.occOutL ((TX)).σ (((TX)).moveSel ((routeReaders X)) ((HRX))) (((TX)).outSelL ((routeReaders X))
      ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎)))) k g ρ h tu) eu ev col))
  (hrepRL : ∀ (k : Fin ((R₀X)).signature.coupons) (ls : List (Fin ((R₀X)).letters)) (hv : ls =
      ((R₀X)).signature.output k) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms ((routeReaders
      X)) (occReadExpr (S := ((R₀X)).signature) k ls hv)) (ρ : ((HX))) (tu : TSel ((routeReaders X))) (col : Fin
      (routeML X).blocks) (eu : tu.map Sigma.fst = ((R₀X)).signature.input k) (ev : (((TX)).outSelL ((routeReaders X))
      ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ρ (occReadExpr k ls hv) ℓ
      tu).map Sigma.fst = ls), routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞)) k ls hv ℓ ρ tu → ∃ r : ((LT.Tb)).Entry, ((LT.Tb)).Represents r (((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ
      (occReadExpr k ls hv) ℓ 1 1 tu (((TX)).outSelL ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ρ (occReadExpr k ls hv) ℓ tu) eu ev col))
  (hKK : LT.K = 𝐃ᵢ.keyK (routeRail X))
  (hleafNodesL : ∀ x : Input D, LeafNodesAt 𝐃ᵢ.leafL 𝐃ᵢ.Zs (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x))
  (hleafFL : ∀ l, LT.leafFlagP.run l = leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X
      (routeTyping X)).islandLabel) l)
  (hleafPL : LT.leafP = routeLeafTDP LT.Tb (routeWL X) (EvenProg.scalarLedgerOps Γ k))
  (hLKL : LT.LK = routeLeafTDLK LT.Tb (routeWL X) (EvenProg.scalarLedgerOps Γ k))
  (hGlL : LT.Gl = routeGlTD X (routeTyping X))
  (hclL : ∀ N, LT.clP.run N = (stateCl (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD
      X) (routeM₀ X)) N)
  (htrPL : ∀ a N, LT.trProgram.run (a, N) = (stateTrT (routeKeyData X (routeTyping X)) (tablePerm D DL DR C X.fixed
      X.finite) (RouteCurTD X) (routeM₀ X)) a N)
  (hcupL : LT.cupFbP = routeCupFbProgram X LT.Tb (EvenProg.scalarLedgerOps Γ k) 𝐊𝐂𝐎 LT.carries (routeLeafTD LT.Tb (routeWL
      X) 𝐊𝐂𝐎) 𝐥𝐨𝐓 ((routeTD X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj :=
      starRingEnd (routeLetters X).K.K)) (fun _ _ _ => none))
  (hcapL : LT.capFbP = routeCapFbProgram X LT.Tb (EvenProg.scalarLedgerOps Γ k) 𝐊𝐂𝐎 LT.carries (routeLeafTD LT.Tb (routeWL
      X) 𝐊𝐂𝐎) 𝐥𝐨𝐓 ((routeTD X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj :=
      starRingEnd (routeLetters X).K.K)) hF' (fun _ _ _ => none))
  (htrFbL : LT.trFbP = EvenProg.trTablePS (stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed
      X.finite)) (stateCl (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀
      X)) (stateTrT (routeKeyData X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀
      X)) (stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed
      X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters
      X).K.K) (RouteCurTD X) (routeM₀ X)) (routeTpTD_input X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) (routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) LT.Tb 𝐊𝐂𝐎 LT.carries (routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)
      (EvenProg.scalarLedgerOps Γ k) ((routeTypedLetterTable (routeKeyData X (routeTyping X)).names (routePerm
      X)).flatten) LT.Gl)
  (hFbWL : LT.FbW = fbWTyped (RT := routeTDatum X) (laws := routeTD_laws X (routeTyping X)) (M := routeML X)
      ((routeTypedLetterTable (routeKeyData X (routeTyping X)).names (routePerm X)).flatten)
      𝐥𝐨𝐓 ((routeTD X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd
      (routeLetters X).K.K)) hF' (fun _ _ _ => none) (stateLoT (routeTD X (routeTyping X)) (tablePerm D DL DR C
      X.fixed X.finite)) (stateCl (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X)
      (routeM₀ X)) (stateTrT (routeKeyData X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X)
      (routeM₀ X)) (stateTpT (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C
      X.fixed X.finite) (routeTypedCouponsOf X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K) (RouteCurTD X) (routeM₀ X)) (routeTpTD_input X (routeTyping X) (rangeSection (routeLetters
      X).K) (starRingEnd (routeLetters X).K.K)) (routeTpTD_output X (routeTyping X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) LT.Tb 𝐊𝐂𝐎 LT.carries (routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)
      (EvenProg.scalarLedgerOps Γ k) LT.Gl)
  (hPtL : 𝐃ᵢ.KeptProbeHypsL (routeRail X) (routeReaders X) (fun t => copySlotConj_apply_one _ _ t) (routeMLs X)
      (𝐃ᵢ.keyK (routeRail X)) LT.Pt (EvenProg.scalarLedgerOps Γ k).wt (hreaders := HRX) (act := 𝔞))
  (hcarriesL : LT.carries = typedCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd
      (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X)))
  (hleafPay : ∀ c ∈ routeLeafTDScales (routeWL X) (routeML_size_pos X) LT.Tb.rep, ∃ g : ScalarLedger Γ k, ((val g :
      (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  (hreadL : ∀ x c' (r : Fin LT.Pt.n), InLines LT.Tb.rep ((routeML X).readRow (routeML_size_pos X) [x] rfl c'
      (LT.Pt.rep r)))
  (hbankTL : ∀ {u v : List (Fin (routeTDatum X).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (routeTDatum
      X).signature u v) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum
      X).readerCount e) (h : (routeTDatum X).Perms) (su sv : SelWord (routeTDatum X)) (eu : su.letters = u) (ev :
      sv.letters = v) (c : Fin (routeML X).blocks), (routeTDatum X).ConsistentNode (routeTD_laws X (routeTyping X)) e
      ℓ → KeepsSel (routeTD_laws X (routeTyping X)) ((𝐊𝐂𝐎)) e → LineExpr (routeML X) e → sv = outSel ((𝐊𝐂𝐎)) e ℓ
      (SelWord.move h su) → InLines ((LT.Tb)).rep (((routeWL X)).fullRowOf (routeML_size_pos X) e ℓ h su sv eu ev c))
  (hinLinesL : ∀ (ρ : HX) {u v : List (Fin (R₀X).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (R₀X).signature u
      v) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeReaders X) e) (h : (routeTDatum
      X).Perms) (s : HX) (tu tv : TSel (routeReaders X)) (eu : tu.letters = u) (ev : tv.letters = v) (c : Fin (routeML
      X).blocks), (routeTDatum X).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TX).dim (TX).σ ((TX).passage
      (routeTD_laws X (routeTyping X))) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 (routeReaders X) ρ e ℓ →
      (TX).KeepsSelL (routeReaders X) (HRX) (couponOutLOf (TX) (routeReaders X) (HRX) (𝐮𝐧) (𝐡𝐮𝐧) (𝐈𝐌) (𝐊𝐂𝐎))
      (routeTD_laws X (routeTyping X)) (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) 𝔞 e → (∀ x ∈ (TX).selWord
      (routeReaders X) (HRX) tv (leftLift (TX).σ v ρ), (routeML X).isLine x.1) → tv = (TX).outSelL (routeReaders X)
      (HRX) (couponOutLOf (TX) (routeReaders X) (HRX) (𝐮𝐧) (𝐡𝐮𝐧) (𝐈𝐌) (𝐊𝐂𝐎)) ρ e ℓ ((TX).moveSel (routeReaders X)
      (HRX) h (leftLift (TX).σ u ρ) tu) → InLines LT.Tb.rep ((routeWL X).fullRowOfL (TX) (routeReaders X) (HRX)
      (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c))
  (hcovGL : ∀ E, (∃ i, (routeGateFam (routeTD X (routeTyping X)) (routeCouponsAt X (routeTyping X)) (routePerm X)
      (routeTypedCouponsOf X (routeTyping X)) 𝐟 𝐜 (tablePerm_dual D DL DR C X.fixed X.finite) (routeCur_perm X
      (routeTyping X)) (routeCur_tr X (routeTyping X)) (routeM₀_mem X)) i = E) → ∀ (ℓ :
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum X).readerCount E.2.2) (h :
      (routeTDatum X).Perms), ∃ a, LT.Pt.lrep a = (routeMLs X).lmat E.2.2 ℓ h ∧ LT.Pt.lout a = E.2.1)
  (hcovIL : ∀ (x : Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) (t : (routeTDatum X).Perms)
      (c : Fin (routeML X).blocks), ∃ e : LT.Pt.Entry, LT.Pt.Represents e ((routeMLs X).prow
      (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c))
  (hprowBL : ∀ {u v : List (Fin (routeTDatum X).letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr (routeTDatum
      X).signature u v) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (routeTDatum X).Perms (routeTDatum
      X).readerCount e), u.length ≤ 3 → (routeTDatum X).ConsistentNode (routeTD_laws X (routeTyping X)) e ℓ → ∀ (h :
      (routeTDatum X).Perms) (sv : SelWord (routeTDatum X)) (ev : sv.letters = v), (∀ s ∈ sv, (routeML X).isLine s.1)
      → ∀ c : Fin (routeML X).blocks, InLinesP LT.Pt.rep ((routeMLs X).prow e ℓ h sv ev c))
  (tup : ∀ (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ},
      (hE : CExpr.expandVars (XX) (WSOF x) (COF x) = some (⟨[], [], E⟩, ps)) → ∀ z : Fin ps.length → Fin (dX),
      (hd : (routeDomPAt X d Cp finite).run (x, List.ofFn z) = true) →
      RouteEntryTupOpenAt X d Cp finite ET code₀' Γ k val LT s₀ hF' c₀ zstarProgram offZ hc₀ hloP hKs hidBank hidValL
          hidValE hrepL hrepRL hKK hleafNodesL hleafFL hleafPL hLKL hGlL hclL htrPL hcupL hcapL htrFbL hFbWL hPtL
              hcarriesL hleafPay hreadL hbankTL hinLinesL hcovGL hcovIL hprowBL x hE z hd)
  (hrootInL : ∀ (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ} (hE : CExpr.expandVars (XX) (WSOF x)
      (COF x) = some (⟨[], [], E⟩, ps)) (z : Fin ps.length → Fin (dX)) (hd : (routeDomPAt X d Cp finite).run (x,
      List.ofFn z) = true) (hz : zstarProgram.run (x, List.ofFn z) = true), TDEntryRootIn (LT.Tb) (EvenProg.scalarLedgerOps
      Γ k) (LT.Gl) (R₀X) (HX) (dX) (TX) (routeReaders X) (HRX) (𝐮𝐧) (𝐡𝐮𝐧) (𝔞) ((XX).letterOf) (𝐭𝐥) (𝐥𝐨𝐓)
      (routeSlotTwistR X) (𝐡𝐜𝐔) (𝐡𝐮𝐧𝐥𝐨) (routeWord_hlo X) (routeWord_hdual X) (routeWord_hmate X) (routeActsOnSortsR
      X) (LT.leafP) (LT.LK) (LT.cupFbP) (LT.capFbP) (LT.Pt) (LT.Rd) (LT.clP) (LT.trProgram) (routeGateEPT X
      (EvenProg.scalarLedgerOps Γ k) LT.Pt) (routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt) s₀ (routeGateWBT X
      (EvenProg.scalarLedgerOps Γ k) LT.Pt) (routeIdWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt) ((routeTable X
      (routeTyping X)).transportLabel) (EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX)
      ((routeWL X).idLetterE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping
      X)) LT.Tb)) (EvenProg.emptyTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)) (max
      (EvenProg.letWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))
      (EvenProg.emptyWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))) (routeOccTP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL
      X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X)))
      (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK (routeML X) ((TX)) ((routeReaders X)) ((HRX))
      (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepL ((textLabelCode (routeTDatum X))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length))) (Finset.univ.sup fun j => ((R₀X).signature.input j).length) (routeRdP
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ
      h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepRL ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1)
      (couponArity ((R₀X)).signature + 1)) (routeRdOP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1) (couponArity
      ((R₀X)).signature + 1)) (routeIslPL LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (R₀X) (dX) (TX) (routeReaders X)
      (HRX) 𝐮𝐧 𝐡𝐮𝐧 𝔞 LT.Pt LT.Rd code₀' (routeLocLP (routeTable X (routeTyping X)) (routeTable X (routeTyping
      X)).islandLabel) (routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
      (probeFoldCL (routeTDatum X) LT.Pt (EvenProg.scalarLedgerOps Γ k) (HX) 0 (EvenProg.progOutC (𝐁𝐊))
      (EvenProg.progOutE (𝐁𝐊)) * 3 ^ probeFoldEL (routeTDatum X) LT.Pt (EvenProg.scalarLedgerOps Γ k) (HX) 0
      (EvenProg.progOutC (𝐁𝐊)) (EvenProg.progOutE (𝐁𝐊))) (probeFoldEL (routeTDatum X) LT.Pt
      (EvenProg.scalarLedgerOps Γ k) (HX) 0 (EvenProg.progOutC (𝐁𝐊)) (EvenProg.progOutE (𝐁𝐊))) (𝐋𝐎𝐂
      LT.Pt) (𝐋𝐅𝐇 LT.Pt) (𝐒𝐕𝐏 LT.Pt)) (rtFrProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (R₀X) (dX) (TX) (routeReaders
      X) (HRX) 𝐮𝐧 𝐡𝐮𝐧 𝔞) ((tabOPK ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((𝐮𝐧))
      ((LT.clP)) (s₀) (((routeTable X (routeTyping X)).transportLabel)) (routeStripLP (routeTable X (routeTyping X))
      (routeTable X (routeTyping X)).islandLabel) (stripOP (R₀ := R₀X) LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (dX)
      (TX) (routeReaders X) (HRX) 𝐮𝐧 𝐡𝐮𝐧 (max 𝐃ᵢ.K (((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries)).foldr (fun y m => max m (max
      y.2.1.length y.2.2.length)) 0))) (kfOP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (dX) (TX) (routeReaders X)
      (HRX) 𝐮𝐧 𝐡𝐮𝐧 (⟨𝐥𝐨𝐓, fun _ a => ⟨0, (𝐡𝐮𝐧 a) ▸ 𝐡𝐩 (𝐮𝐧 a)⟩, fun _ => 1⟩ : DecoReading (routeTDatum X)) 𝐈𝐌
      (routeDatumAt X (routeTyping X)).lo 𝐭𝐥 (routeTableSide X).table 𝐊𝐂𝐎 (readerCount_le_textLabelCount (routeTDatum
      X)) (𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries) (𝐃ᵢ.keyK (routeRail X)) ((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries).foldr (fun y m => max m
      ((((routeTableSide X).table y.1 y.2.1 y.2.2).map fun e => (readSlots e).length).getD 0)) 0) (𝐃ᵢ.keyK (routeRail
      X)))).comp (rtFrProgram ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X))
      ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)))) (routeIslandTokP X code₀') (routeCarry X) (InputBits D) (routeEnvIn X d Cp finite
      LT.env) (routeDatumAt X (routeTyping X)).lo (routeDatumAt X (routeTyping X)).lo_dual_datum (routeRail X)
      (routeTableSide X).table ((routeNTPrograms X).readLetter) (readLetter_run_route X (routeNTPrograms X))
      (textLabelCode (routeTDatum X)) (code₀') (𝐈𝐌) (𝐊𝐂𝐎) (stateCl (routeTD X (routeTyping X)) (tablePerm D DL DR C
      X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (stateTrT (routeKeyData X (routeTyping X)) (tablePerm D DL DR C
      X.fixed X.finite) (RouteCurTD X) (routeM₀ X)) (readerCount_le_textLabelCount (routeTDatum X)) (𝐃ᵢ.stripL)
      (LT.carries) (routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎) (routeGateET X (EvenProg.scalarLedgerOps Γ k) LT.Pt) (routeIdET
      X (EvenProg.scalarLedgerOps Γ k) LT.Pt) (routeLeafTDCol LT.Tb (routeWL X)) ((routeWL X).idLetterE (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb) ((routeWL
      X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)
      (𝐥𝐨𝐓) ((routeTD X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd
      (routeLetters X).K.K)) hF' (routeWL X) (routeTwist X (routeTyping X)) (coreCloseL (routeIslandKinds X))
      (coreLocalL (routeIslandKinds X)) (coreLeafL (routeIslandKinds X)) (max ((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries).foldr
      (fun y m => max m ((((routeTableSide X).table y.1 y.2.1 y.2.2).map fun e => (readSlots e).length).getD 0)) 0)
      (𝐃ᵢ.keyK (routeRail X))) (walkFoldCL (routeTDatum X) ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((HX)) (tdCapK0
      (routeTDatum X) ((R₀X))) (EvenProg.progOutC (tdLeafRP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl))
      ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)) (EvenProg.liftInPP (EvenProg.elLRecs
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX)) ((dX)))) ((LT.leafP)) ((LT.LK))
      ((LT.cupFbP)) ((LT.capFbP)) ((LT.Pt)) ((LT.Rd)) ((LT.clP)) ((LT.trProgram)) ((routeGateEPT X (EvenProg.scalarLedgerOps
      Γ k) LT.Pt)) ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) (s₀) ((routeGateWBT X
      (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) (((routeTable X
      (routeTyping X)).transportLabel)) ((EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX)
      ((routeWL X).idLetterE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping
      X)) LT.Tb))) ((EvenProg.emptyTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))) ((max
      (EvenProg.letWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))
      (EvenProg.emptyWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL
      X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X)))
      (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK (routeML X) ((TX)) ((routeReaders X)) ((HRX))
      (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepL ((textLabelCode (routeTDatum X))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)) ((routeRdP
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ
      h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepRL ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1)
      (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1) (couponArity
      ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))))) (EvenProg.progOutE (tdLeafRP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))
      (EvenProg.liftInPP (EvenProg.elLRecs ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX))
      ((dX)))) ((LT.leafP)) ((LT.LK)) ((LT.cupFbP)) ((LT.capFbP)) ((LT.Pt)) ((LT.Rd)) ((LT.clP)) ((LT.trProgram))
      ((routeGateEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt))
      (s₀) ((routeGateWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdWBT X (EvenProg.scalarLedgerOps Γ k)
      LT.Pt)) (((routeTable X (routeTyping X)).transportLabel)) ((EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ
      k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜)
      (routeTwist X (routeTyping X)) LT.Tb))) ((EvenProg.emptyTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL
      X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X))
      LT.Tb))) ((max (EvenProg.letWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE
      (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))
      (EvenProg.emptyWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL
      X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X)))
      (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK (routeML X) ((TX)) ((routeReaders X)) ((HRX))
      (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepL ((textLabelCode (routeTDatum X))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)) ((routeRdP
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ
      h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepRL ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1)
      (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1) (couponArity
      ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))))) (EvenProg.progOutC (𝐈𝐂)) (EvenProg.progOutE (𝐈𝐂)) * (tdCapK1R
      (routeTDatum X) ((HX)) + ((max ((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries).foldr (fun y m => max m ((((routeTableSide
      X).table y.1 y.2.1 y.2.2).map fun e => (readSlots e).length).getD 0)) 0) (𝐃ᵢ.keyK (routeRail X)))) + 1 + 1) ^
      walkFoldEL (routeTDatum X) ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((HX)) (tdCapK0 (routeTDatum X) ((R₀X)))
      (EvenProg.progOutC (tdLeafRP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)) (EvenProg.liftInPP (EvenProg.elLRecs ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX)) ((dX)))) ((LT.leafP)) ((LT.LK)) ((LT.cupFbP))
      ((LT.capFbP)) ((LT.Pt)) ((LT.Rd)) ((LT.clP)) ((LT.trProgram)) ((routeGateEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt))
      ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) (s₀) ((routeGateWBT X (EvenProg.scalarLedgerOps Γ k)
      LT.Pt)) ((routeIdWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) (((routeTable X (routeTyping X)).transportLabel))
      ((EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))
      ((EvenProg.emptyTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))) ((max (EvenProg.letWB LT.Tb
      (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)) (EvenProg.emptyWB LT.Tb
      (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat
      𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌))
      ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX))
      (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK
      (routeML X) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
      ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) hrepL ((textLabelCode (routeTDatum
      X))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)) ((routeRdP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X)
      𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h
      s tu tv eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders
      X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) hrepRL ((textLabelCode (routeTDatum X)))
      (couponArity ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
      (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X)))
      (couponArity ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X))
      ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)))))
      (EvenProg.progOutE (tdLeafRP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)) (EvenProg.liftInPP (EvenProg.elLRecs ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX)) ((dX)))) ((LT.leafP)) ((LT.LK)) ((LT.cupFbP))
      ((LT.capFbP)) ((LT.Pt)) ((LT.Rd)) ((LT.clP)) ((LT.trProgram)) ((routeGateEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt))
      ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) (s₀) ((routeGateWBT X (EvenProg.scalarLedgerOps Γ k)
      LT.Pt)) ((routeIdWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) (((routeTable X (routeTyping X)).transportLabel))
      ((EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))
      ((EvenProg.emptyTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))) ((max (EvenProg.letWB LT.Tb
      (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)) (EvenProg.emptyWB LT.Tb
      (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat
      𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌))
      ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX))
      (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK
      (routeML X) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
      ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) hrepL ((textLabelCode (routeTDatum
      X))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)) ((routeRdP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X)
      𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h
      s tu tv eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders
      X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) hrepRL ((textLabelCode (routeTDatum X)))
      (couponArity ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
      (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X)))
      (couponArity ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X))
      ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)))))
      (EvenProg.progOutC (𝐈𝐂)) (EvenProg.progOutE (𝐈𝐂))) (walkFoldEL (routeTDatum X) ((LT.Tb))
          ((EvenProg.scalarLedgerOps Γ k)) ((HX))
      (tdCapK0 (routeTDatum X) ((R₀X))) (EvenProg.progOutC (tdLeafRP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k))
      ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)) (EvenProg.liftInPP
      (EvenProg.elLRecs ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX)) ((dX)))) ((LT.leafP))
      ((LT.LK)) ((LT.cupFbP)) ((LT.capFbP)) ((LT.Pt)) ((LT.Rd)) ((LT.clP)) ((LT.trProgram)) ((routeGateEPT X
      (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) (s₀) ((routeGateWBT
      X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) (((routeTable X
      (routeTyping X)).transportLabel)) ((EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX)
      ((routeWL X).idLetterE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping
      X)) LT.Tb))) ((EvenProg.emptyTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))) ((max
      (EvenProg.letWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX)
      (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))
      (EvenProg.emptyWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL
      X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X)))
      (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK (routeML X) ((TX)) ((routeReaders X)) ((HRX))
      (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepL ((textLabelCode (routeTDatum X))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)) ((routeRdP
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ
      h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepRL ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1)
      (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1) (couponArity
      ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))))) (EvenProg.progOutE (tdLeafRP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))
      (EvenProg.liftInPP (EvenProg.elLRecs ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX))
      ((dX)))) ((LT.leafP)) ((LT.LK)) ((LT.cupFbP)) ((LT.capFbP)) ((LT.Pt)) ((LT.Rd)) ((LT.clP)) ((LT.trProgram))
      ((routeGateEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt))
      (s₀) ((routeGateWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdWBT X (EvenProg.scalarLedgerOps Γ k)
      LT.Pt)) (((routeTable X (routeTyping X)).transportLabel)) ((EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ
      k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜)
      (routeTwist X (routeTyping X)) LT.Tb))) ((EvenProg.emptyTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL
      X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X))
      LT.Tb))) ((max (EvenProg.letWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE
      (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))
      (EvenProg.emptyWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX)
      (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL
      X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X)))
      (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK (routeML X) ((TX)) ((routeReaders X)) ((HRX))
      (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepL ((textLabelCode (routeTDatum X))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)) ((routeRdP
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ
      h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) hrepRL ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1)
      (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1) (couponArity
      ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))))) (EvenProg.progOutC (𝐈𝐂)) (EvenProg.progOutE (𝐈𝐂)))
      (routeReaders_le_textLabelCount X) (WSOF) (COF) x z
          (routeEntryTupDataAt X d Cp finite ET code₀' Γ k val LT s₀ hF' c₀ zstarProgram offZ hc₀ hloP hKs hidBank
              hidValL hidValE hrepL hrepRL hKK hleafNodesL hleafFL hleafPL hLKL hGlL hclL htrPL hcupL hcapL htrFbL
                  hFbWL hPtL hcarriesL hleafPay hreadL hbankTL hinLinesL hcovGL hcovIL hprowBL x hE z hd
                      (tup x hE z hd)))

end Route

end SymPlGH.Record.Direct
