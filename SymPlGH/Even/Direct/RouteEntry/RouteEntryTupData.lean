module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryLedgerOpen

/-!
# The data of an entry of the route at a tuple

See Lemma 14.37: `RouteEntryLedgerOpen.tupData`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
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
attribute [local irreducible] Forced routeEntryEnvL

set_option genInjectivity false

set_option genSizeOfSpec false


/-- The block program of the probe tables of the ledger tables `LT`. -/
local notation "𝐁𝐊" => routeEntryBlkPL X d Cp finite LT


/-- The column program of the island evaluation at the ledger tables `LT`. -/
local notation "𝐈𝐂" => routeEntryIslColTD X d Cp finite LT code₀'



variable {X d Cp finite} in
set_option maxHeartbeats 400000 in
/-- **The data of an entry of the route on a ledger at a tuple of the domain** (Lemmas 14.36 and 14.37): the data of an
entry from its premises (`RouteEntryTupleOpen.data`), without the support witness. -/
def RouteEntryLedgerOpen.tupData
    {ET : RouteEnvTables X} {d₀' : ℕ} {code₀' : (R₀X).Perms ↪ Fin d₀'} {Γ : Type} [CommGroup Γ]
    [Fintype (CommGroup.torsion Γ)] {k : ℕ} {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ}
    {LT : RouteEntryLedgerTables X Γ k val} (O : RouteEntryLedgerOpen X d Cp finite ET code₀' Γ k val LT)
    (x : Input D) {E : OExpr (R₀X).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (XX) (WSOF x) (COF x) = some (⟨[], [], E⟩, ps))
    (z : Fin ps.length → Fin (dX)) (hd : (routeDomPAt X d Cp finite).run (x, List.ofFn z) = true) :
    TDEntryTupleData (LT.Tb) (EvenProg.scalarLedgerOps Γ k) (LT.Gl) (R₀X) (HX) (dX) (TX) (routeReaders X) (HRX) (𝐮𝐧)
      (𝐡𝐮𝐧) (𝔞) (𝐂₀.lo) (𝐭𝐥) (𝐥𝐨𝐓) (routeSlotTwistR X) (𝐡𝐜𝐔) (𝐡𝐮𝐧𝐥𝐨) (routeWord_hlo X) (routeWord_hdual X)
      (routeWord_hmate X) (routeActsOnSortsR X) (LT.leafP) (LT.LK) (LT.cupFbP) (LT.capFbP) (LT.Pt) (LT.Rd) (LT.clP)
      (LT.trProgram) (routeGateEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt) (routeIdEPT X (EvenProg.scalarLedgerOps Γ k)
      LT.Pt) (O.s₀) (routeGateWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt) (routeIdWBT X (EvenProg.scalarLedgerOps Γ k)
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
      (routeTyping X))) ((𝔞))) (O.hrepL) ((textLabelCode (routeTDatum X))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length))) (Finset.univ.sup fun j => ((R₀X).signature.input j).length) (routeRdP
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ
      h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) (O.hrepRL) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1)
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
      ((LT.clP)) ((O.s₀)) (((routeTable X (routeTyping X)).transportLabel)) (routeStripLP (routeTable X (routeTyping
      X)) (routeTable X (routeTyping X)).islandLabel) (stripOP (R₀ := R₀X) LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl
      (dX) (TX) (routeReaders X) (HRX) 𝐮𝐧 𝐡𝐮𝐧 (max 𝐃ᵢ.K (((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries)).foldr (fun y m => max m (max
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
      (routeLetters X).K.K)) (O.hF') (routeWL X) (routeTwist X (routeTyping X)) (coreCloseL (routeIslandKinds X))
      (coreLocalL (routeIslandKinds X)) (coreLeafL (routeIslandKinds X)) (max ((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries).foldr
      (fun y m => max m ((((routeTableSide X).table y.1 y.2.1 y.2.2).map fun e => (readSlots e).length).getD 0)) 0)
      (𝐃ᵢ.keyK (routeRail X))) (walkFoldCL (routeTDatum X) ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((HX)) (tdCapK0
      (routeTDatum X) ((R₀X))) (EvenProg.progOutC (tdLeafRP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl))
      ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)) (EvenProg.liftInPP (EvenProg.elLRecs
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX)) ((dX)))) ((LT.leafP)) ((LT.LK))
      ((LT.cupFbP)) ((LT.capFbP)) ((LT.Pt)) ((LT.Rd)) ((LT.clP)) ((LT.trProgram)) ((routeGateEPT X (EvenProg.scalarLedgerOps
      Γ k) LT.Pt)) ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((O.s₀)) ((routeGateWBT X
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
      (routeTyping X))) ((𝔞))) (O.hrepL) ((textLabelCode (routeTDatum X))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)) ((routeRdP
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ
      h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) (O.hrepRL) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1)
      (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1) (couponArity
      ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))))) (EvenProg.progOutE (tdLeafRP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))
      (EvenProg.liftInPP (EvenProg.elLRecs ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX))
      ((dX)))) ((LT.leafP)) ((LT.LK)) ((LT.cupFbP)) ((LT.capFbP)) ((LT.Pt)) ((LT.Rd)) ((LT.clP)) ((LT.trProgram))
      ((routeGateEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt))
      ((O.s₀)) ((routeGateWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdWBT X (EvenProg.scalarLedgerOps Γ k)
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
      (routeTyping X))) ((𝔞))) (O.hrepL) ((textLabelCode (routeTDatum X))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)) ((routeRdP
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ
      h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) (O.hrepRL) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1)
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
      ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((O.s₀)) ((routeGateWBT X (EvenProg.scalarLedgerOps Γ k)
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
      ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) (O.hrepL) ((textLabelCode (routeTDatum
      X))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)) ((routeRdP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X)
      𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h
      s tu tv eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders
      X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) (O.hrepRL) ((textLabelCode (routeTDatum X)))
      (couponArity ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
      (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X)))
      (couponArity ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X))
      ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)))))
      (EvenProg.progOutE (tdLeafRP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)) (EvenProg.liftInPP (EvenProg.elLRecs ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX)) ((dX)))) ((LT.leafP)) ((LT.LK)) ((LT.cupFbP))
      ((LT.capFbP)) ((LT.Pt)) ((LT.Rd)) ((LT.clP)) ((LT.trProgram)) ((routeGateEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt))
      ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((O.s₀)) ((routeGateWBT X (EvenProg.scalarLedgerOps Γ k)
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
      ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) (O.hrepL) ((textLabelCode (routeTDatum
      X))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)) ((routeRdP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X)
      𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h
      s tu tv eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders
      X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) (O.hrepRL) ((textLabelCode (routeTDatum X)))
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
      (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((O.s₀))
      ((routeGateWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt))
      (((routeTable X (routeTyping X)).transportLabel)) ((EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k)
      (routeReaders X) (HX) ((routeWL X).idLetterE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜)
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
      (routeTyping X))) ((𝔞))) (O.hrepL) ((textLabelCode (routeTDatum X))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)) ((routeRdP
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ
      h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) (O.hrepRL) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1)
      (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1) (couponArity
      ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))))) (EvenProg.progOutE (tdLeafRP ((LT.Tb))
      ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))
      (EvenProg.liftInPP (EvenProg.elLRecs ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX))
      ((dX)))) ((LT.leafP)) ((LT.LK)) ((LT.cupFbP)) ((LT.capFbP)) ((LT.Pt)) ((LT.Rd)) ((LT.clP)) ((LT.trProgram))
      ((routeGateEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt))
      ((O.s₀)) ((routeGateWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdWBT X (EvenProg.scalarLedgerOps Γ k)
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
      (routeTyping X))) ((𝔞))) (O.hrepL) ((textLabelCode (routeTDatum X))) ((Finset.univ.sup fun j =>
      ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)) ((routeRdP
      ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders
      X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL
      ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ
      h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
      (routeTyping X))) ((𝔞))) (O.hrepRL) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1)
      (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X))
      ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
      ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1) (couponArity
      ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX))
      ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))))) (EvenProg.progOutC (𝐈𝐂)) (EvenProg.progOutE (𝐈𝐂)))
      (routeReaders_le_textLabelCount X) (WSOF) (COF) x (List.ofFn z) :=
  tuple_data% (O.tup x hE z hd)

end Route

end SymPlGH.Record.Direct
