module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupData
public import SymPlGH.Util.KernelTerms

/-!
# The data of the entry of the record of the text at the route

Lemma 14.37: `RouteEntryLedgerOpen.data`, `RouteEntryOpen`, `routeEntryDataOf`.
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



open Lean Meta Elab Term in
/-- `live_of% W`: for `W` of type `RouteWitnessOpen a₁ … aₙ` (up to unfolding definitions), the term
`RouteWitnessOpen.hliveA a₁ … aₙ W`, its arguments read off the type of `W`; their agreement with the binders is
checked by the kernel. -/
local elab "live_of% " t:term:max : term => do
  let o ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let o ← instantiateMVars o
  let mut ty ← instantiateMVars (← inferType o)
  while !ty.getAppFn.isConstOf ``RouteWitnessOpen do
    let some ty' ← unfoldDefinition? ty | throwError "live_of%: the type is not `RouteWitnessOpen`"
    ty := ty'.headBeta
  let .const _ us := ty.getAppFn | throwError "live_of%: the type is not an application of a constant"
  return mkAppN (mkConst ``RouteWitnessOpen.hliveA us) (ty.getAppArgs.push o)

variable {X d Cp finite} in
set_option maxHeartbeats 1000000 in
/-- **The data of an entry of the route on a ledger from its premises** (Lemmas 14.36 and 14.37): the lines,
letters, twists and coupons of the route, the tables of the ledger with the environment `routeEnvIn` over them, the
root data at the premises `Ow` of the support witness, and at every tuple of the domain the data of an entry from
its premises (`RouteEntryTupleOpen.data`) with the root data of the entry. -/
def RouteEntryLedgerOpen.data
    {ET : RouteEnvTables X} {d₀' : ℕ} {code₀' : (R₀X).Perms ↪ Fin d₀'} {Γ : Type} [CommGroup Γ]
    [Fintype (CommGroup.torsion Γ)] {k : ℕ} {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ}
    {LT : RouteEntryLedgerTables X Γ k val} (O : RouteEntryLedgerOpen X d Cp finite ET code₀' Γ k val LT)
    (Ow : RouteWitnessOpenAt X d Cp finite ET code₀') :
    RouteEntryLedgerData X (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1) Γ k val where
  M := routeML X
  hsize := routeML_size_pos X
  Tb := LT.Tb
  Gl := LT.Gl
  un := 𝐮𝐧
  hun := 𝐡𝐮𝐧
  act := 𝔞
  xl := 𝐂₀.lo
  tl := 𝐭𝐥
  loT := 𝐥𝐨𝐓
  Am := routeTwist X (routeTyping X)
  τ := copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X))
  hτ := routeSlotTwistR X
  hcount := 𝐡𝐜𝐔
  hunlo := 𝐡𝐮𝐧𝐥𝐨
  hlo := routeWord_hlo X
  hdual := routeWord_hdual X
  hmate := routeWord_hmate X
  hS := routeActsOnSortsR X
  leafP := LT.leafP
  LK := LT.LK
  cupFbP := LT.cupFbP
  capFbP := LT.capFbP
  Pt := LT.Pt
  Rd := LT.Rd
  clP := LT.clP
  trProgram := LT.trProgram
  gateEP := routeGateEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt
  idEP := routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt
  s₀ := O.s₀
  WG := routeGateWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt
  WI := routeIdWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt
  trLabel := (routeTable X (routeTyping X)).transportLabel
  letProgram := EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX)
    (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)
  emptyP := EvenProg.emptyTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X)
    (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)
  LKi := max (EvenProg.letWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX)
    (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)) (EvenProg.emptyWB
    LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature
    (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))
  occTP := routeOccTP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX))
    (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev
    c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X)))
    (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK (routeML X) ((TX)) ((routeReaders X)) ((HRX))
    (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
    (routeTyping X))) ((𝔞))) (O.hrepL) ((textLabelCode (routeTDatum X))) ((Finset.univ.sup fun j =>
    ((R₀X).signature.input j).length))
  mI := Finset.univ.sup fun j => ((R₀X).signature.input j).length
  rdP := routeRdP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X))
    ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎)) ((𝐈𝐌)) (couponOutLOf ((TX))
    ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL
    X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X)))
    (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X)) (routeMat 𝐂₀ 𝐟 𝐜)
    ((routeTwist X (routeTyping X))) ((𝔞))) (O.hrepRL) ((textLabelCode (routeTDatum X))) (couponArity
    ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1)
  rdOP := routeRdOP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X))
    ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎)))
    ((textLabelCode (routeTDatum X))) (couponArity ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1)
  islP := routeIslPL LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (R₀X) (dX) (TX) (routeReaders X) (HRX) 𝐮𝐧 𝐡𝐮𝐧 𝔞 LT.Pt
    LT.Rd code₀' (routeLocLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeStripLP
    (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (probeFoldCL (routeTDatum X) LT.Pt
    (EvenProg.scalarLedgerOps Γ k) (HX) 0 (EvenProg.progOutC (𝐁𝐊)) (EvenProg.progOutE (𝐁𝐊)) * 3 ^
    probeFoldEL (routeTDatum X) LT.Pt (EvenProg.scalarLedgerOps Γ k) (HX) 0 (EvenProg.progOutC (𝐁𝐊))
    (EvenProg.progOutE (𝐁𝐊))) (probeFoldEL (routeTDatum X) LT.Pt (EvenProg.scalarLedgerOps Γ k) (HX) 0
    (EvenProg.progOutC (𝐁𝐊)) (EvenProg.progOutE (𝐁𝐊))) (𝐋𝐎𝐂 LT.Pt) (𝐋𝐅𝐇 LT.Pt) (𝐒𝐕𝐏 LT.Pt)
  rtP := rtFrProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (R₀X) (dX) (TX) (routeReaders X) (HRX) 𝐮𝐧 𝐡𝐮𝐧 𝔞
  tabOP := (tabOPK ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((𝐮𝐧)) ((LT.clP))
    ((O.s₀)) (((routeTable X (routeTyping X)).transportLabel)) (routeStripLP (routeTable X (routeTyping X))
    (routeTable X (routeTyping X)).islandLabel) (stripOP (R₀ := R₀X) LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (dX)
    (TX) (routeReaders X) (HRX) 𝐮𝐧 𝐡𝐮𝐧 (max 𝐃ᵢ.K (((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries)).foldr (fun y m => max m (max
    y.2.1.length y.2.2.length)) 0))) (kfOP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (dX) (TX) (routeReaders X) (HRX)
    𝐮𝐧 𝐡𝐮𝐧 (⟨𝐥𝐨𝐓, fun _ a => ⟨0, (𝐡𝐮𝐧 a) ▸ 𝐡𝐩 (𝐮𝐧 a)⟩, fun _ => 1⟩ : DecoReading (routeTDatum X)) 𝐈𝐌 (routeDatumAt X
    (routeTyping X)).lo 𝐭𝐥 (routeTableSide X).table 𝐊𝐂𝐎 (readerCount_le_textLabelCount (routeTDatum X)) (𝐃ᵢ.locals ++
    𝐃ᵢ.leafEntries) (𝐃ᵢ.keyK (routeRail X)) ((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries).foldr (fun y m => max m ((((routeTableSide
    X).table y.1 y.2.1 y.2.2).map fun e => (readSlots e).length).getD 0)) 0) (𝐃ᵢ.keyK (routeRail X)))).comp (rtFrProgram
    ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧))
    ((𝐡𝐮𝐧)) ((𝔞)))
  islandTokProgram := routeIslandTokP X code₀'
  carriesC := routeCarry X
  envInP := routeEnvIn X d Cp finite LT.env
  letterP := (routeNTPrograms X).readLetter
  letter_run := readLetter_run_route X (routeNTPrograms X)
  d₀ := d₀'
  code₀ := code₀'
  mat := routeMat 𝐂₀ 𝐟 𝐜
  Im := 𝐈𝐌
  couponOut := 𝐊𝐂𝐎
  couponLetters := kindCouponOut_letters (routeTDatum X) (routeTD_readerCount_pos X (routeML X))
  cl := stateCl (routeTD X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)
  tr := stateTrT (routeKeyData X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)
  hr := readerCount_le_textLabelCount (routeTDatum X)
  stripL := 𝐃ᵢ.stripL
  carries := LT.carries
  leaf := routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎
  gateE := routeGateET X (EvenProg.scalarLedgerOps Γ k) LT.Pt
  idE := routeIdET X (EvenProg.scalarLedgerOps Γ k) LT.Pt
  leafCol := routeLeafTDCol LT.Tb (routeWL X)
  letE := (routeWL X).idLetterE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X
    (routeTyping X)) LT.Tb
  emptyE := (routeWL X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X
    (routeTyping X)) LT.Tb
  lo' := 𝐥𝐨𝐓
  hd' := (routeTD X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd
    (routeLetters X).K.K)
  hF' := O.hF'
  WL := routeWL X
  Aw := routeTwist X (routeTyping X)
  closeL := coreCloseL (routeIslandKinds X)
  localL := coreLocalL (routeIslandKinds X)
  leafL := coreLeafL (routeIslandKinds X)
  KT := max ((𝐃ᵢ.locals ++ 𝐃ᵢ.leafEntries).foldr (fun y m => max m ((((routeTableSide X).table y.1 y.2.1 y.2.2).map
    fun e => (readSlots e).length).getD 0)) 0) (𝐃ᵢ.keyK (routeRail X))
  Cw := walkFoldCL (routeTDatum X) ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((HX)) (tdCapK0 (routeTDatum X) ((R₀X)))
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
    (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀
    𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((R₀X))
    ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌))
    ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX))
    (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK
    (routeML X) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
    ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) (O.hrepL) ((textLabelCode (routeTDatum
    X))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j =>
    ((R₀X).signature.input j).length)) ((routeRdP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX))
    ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎))
    ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv
    eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
    (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X))
    (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) (O.hrepRL) ((textLabelCode (routeTDatum X)))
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
    (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀
    𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((R₀X))
    ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌))
    ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX))
    (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK
    (routeML X) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
    ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) (O.hrepL) ((textLabelCode (routeTDatum
    X))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j =>
    ((R₀X).signature.input j).length)) ((routeRdP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX))
    ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎))
    ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv
    eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
    (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X))
    (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) (O.hrepRL) ((textLabelCode (routeTDatum X)))
    (couponArity ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb))
    ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
    (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X)))
    (couponArity ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X))
    ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)))))
    (EvenProg.progOutC (𝐈𝐂)) (EvenProg.progOutE (𝐈𝐂)) * (tdCapK1R (routeTDatum X) ((HX)) + ((max ((𝐃ᵢ.locals
    ++ 𝐃ᵢ.leafEntries).foldr (fun y m => max m ((((routeTableSide X).table y.1 y.2.1 y.2.2).map fun e => (readSlots
    e).length).getD 0)) 0) (𝐃ᵢ.keyK (routeRail X)))) + 1 + 1) ^ walkFoldEL (routeTDatum X) ((LT.Tb))
    ((EvenProg.scalarLedgerOps Γ k)) ((HX)) (tdCapK0 (routeTDatum X) ((R₀X))) (EvenProg.progOutC (tdLeafRP ((LT.Tb))
    ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))
    (EvenProg.liftInPP (EvenProg.elLRecs ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX)) ((dX))))
    ((LT.leafP)) ((LT.LK)) ((LT.cupFbP)) ((LT.capFbP)) ((LT.Pt)) ((LT.Rd)) ((LT.clP)) ((LT.trProgram)) ((routeGateEPT X
    (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdEPT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((O.s₀))
    ((routeGateWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt)) ((routeIdWBT X (EvenProg.scalarLedgerOps Γ k) LT.Pt))
    (((routeTable X (routeTyping X)).transportLabel)) ((EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k)
    (routeReaders X) (HX) ((routeWL X).idLetterE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜)
    (routeTwist X (routeTyping X)) LT.Tb))) ((EvenProg.emptyTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL
    X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))
    ((max (EvenProg.letWB LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX)
    (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)) (EvenProg.emptyWB
    LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature
    (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k))
    ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
    ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX))
    (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK
    (routeML X) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
    ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) (O.hrepL) ((textLabelCode (routeTDatum
    X))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j =>
    ((R₀X).signature.input j).length)) ((routeRdP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX))
    ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎))
    ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv
    eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
    (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X))
    (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) (O.hrepRL) ((textLabelCode (routeTDatum X)))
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
    (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀
    𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((R₀X))
    ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌))
    ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX))
    (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK
    (routeML X) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
    ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) (O.hrepL) ((textLabelCode (routeTDatum
    X))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j =>
    ((R₀X).signature.input j).length)) ((routeRdP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX))
    ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎))
    ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv
    eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
    (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X))
    (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) (O.hrepRL) ((textLabelCode (routeTDatum X)))
    (couponArity ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb))
    ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
    (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X)))
    (couponArity ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X))
    ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)))))
    (EvenProg.progOutC (𝐈𝐂)) (EvenProg.progOutE (𝐈𝐂))
  ew := walkFoldEL (routeTDatum X) ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((HX)) (tdCapK0 (routeTDatum X) ((R₀X)))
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
    (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀
    𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((R₀X))
    ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌))
    ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX))
    (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK
    (routeML X) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
    ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) (O.hrepL) ((textLabelCode (routeTDatum
    X))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j =>
    ((R₀X).signature.input j).length)) ((routeRdP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX))
    ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎))
    ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv
    eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
    (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X))
    (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) (O.hrepRL) ((textLabelCode (routeTDatum X)))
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
    (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀
    𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) ((routeOccTP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((R₀X))
    ((dX)) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌))
    ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX))
    (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccOK
    (routeML X) ((TX)) ((routeReaders X)) ((HRX)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
    ((𝐈𝐌)) ((𝐊𝐂𝐎))) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) (O.hrepL) ((textLabelCode (routeTDatum
    X))) ((Finset.univ.sup fun j => ((R₀X).signature.input j).length)))) ((Finset.univ.sup fun j =>
    ((R₀X).signature.input j).length)) ((routeRdP ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX))
    ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐊𝐂𝐎)) ((LT.carries)) ((routeLeafTD LT.Tb (routeWL X) 𝐊𝐂𝐎))
    ((𝐈𝐌)) (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) (fun ρ {_u _v} e ℓ h s tu tv
    eu ev c => ((routeWL X)).fullRowOfL ((TX)) ((routeReaders X)) ((HRX)) (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X
    (routeTyping X))) (routeML_size_pos X) ρ e ℓ h s tu tv eu ev c) (routeOccROK (routeML X) ((TX)) ((routeReaders X))
    (routeMat 𝐂₀ 𝐟 𝐜) ((routeTwist X (routeTyping X))) ((𝔞))) (O.hrepRL) ((textLabelCode (routeTDatum X)))
    (couponArity ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1))) ((routeRdOP ((LT.Tb))
    ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧))
    (couponOutLOf ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝐈𝐌)) ((𝐊𝐂𝐎))) ((textLabelCode (routeTDatum X)))
    (couponArity ((R₀X)).signature + 1) (couponArity ((R₀X)).signature + 1))) (moveRtProgram ((TX)) ((routeReaders X))
    ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞))) (rtAToksProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)))))
    (EvenProg.progOutC (𝐈𝐂)) (EvenProg.progOutE (𝐈𝐂))
  c₀ := O.c₀
  hrL := routeReaders_le_textLabelCount X
  domP := routeDomPAt X d Cp finite
  zstarProgram := O.zstarProgram
  off := fun x _ _ hE z hd => routeDomPAt_off X d Cp finite x hE z hd
  offZ := O.offZ
  tup := fun x {_E} {_ps} hE z hd => kterm% (tuple_data% (O.tup x hE z hd))
  root := fun x {E} {ps} hE z hd hz =>
    { hvis := fun g hg hl {_E} {_qs} h => ⟨fun _ => ((routeWitnessOpen_hleaf X (fun x => ((routeDesignAt X d Cp
        finite).replay.run x).1) (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel :=
        (routeTable X (routeTyping X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X))
        (routeTable X (routeTyping X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite)
        (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (routeEnv_hc X d Cp
        finite)) x g hg hl h).1, ((routeWitnessOpen_hleaf X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1)
        (routeReaders_pos X (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping
        X)).transportLabel) (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping
        X)).islandLabel) (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
        (routeEnvS X d Cp finite) (routeFamStates_env X d Cp finite) (routeEnv_hc X d Cp finite)) x g hg hl h).2.1,
        ((routeWitnessOpen_hleaf X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) (routeReaders_pos X
        (routeML X)) (fun _ => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
        (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
        (routeTableSide X).NT.listOne) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite) (routeEnvS X d Cp finite)
        (routeFamStates_env X d Cp finite) (routeEnv_hc X d Cp finite)) x g hg hl h).2.2⟩
      hroot := fun ℓ _ => routeLift_eq_rootRead (TD := 𝐂) (s := routePerm X) (C := 𝐂₀) (laws := routeTD_laws X
        (routeTyping X)) (readers := routeReaders X) (hreaders := 𝐡𝐫₀) (W := routeWL X) (hsize := routeML_size_pos X)
        (hA := routeTwist_laws X (routeTyping X)) (h₀ := (O.hc₀)) E ℓ
      hcons := fun ℓ h => routeLift_cons_of_ne_zero (TD := 𝐂) (s := routePerm X) (C := 𝐂₀) (laws := routeTD_laws X
        (routeTyping X)) (readers := routeReaders X) (hreaders := 𝐡𝐫₀) (hA := routeTwist_laws X (routeTyping X)) (hT
        := routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed
        X.finite) (routeTD_laws X (routeTyping X))) E ℓ h
      huniq := by
          intro ℓ ℓ' y τ hc hc' hy hy' hτ hτ'
          have h := hE.symm.trans ((routeEnv_hexp X d Cp finite x).trans
            (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)
          injection h with h
          injection h with h hp
          injection h with _ h
          injection h with _ h
          subst hp
          subst h
          exact routeLift_eq_of_agrees (TD := 𝐂) (s := routePerm X) (C := 𝐂₀)
            (laws := routeTD_laws X (routeTyping X)) (readers := routeReaders X)
            (code := textLabelCode (routeTDatum X)) (hrL := routeReaders_le_textLabelCount X)
            (hcover := routeFam_hcover₀ X (M := routeML X) (Pf := 𝐏𝐟) (cf := 𝐜𝐟)
              (hEf := fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose_spec) (wpf := 𝐰𝐩𝐟)
              (hwp := fun _ => rfl) (hML := routeML_isLine X) x) _ _ _ ℓ ℓ' y τ hc hc' hy hy' hτ hτ'
      hfit := by kernel_exact_at_goal (oracleFits_stripRefAt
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
      hdef := by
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
              (routeFinal_labelComponents X d Cp finite ξ)) (hanc := routeWitnessOpen_hanc)
                  (hfree := fun {_} hT typed {_} hv {_} hr => anchorEnd_of_freeEnd_route X hT typed hv hr)
                      (tp := stateTpT (routeTD X (routeTyping X))
              (routeCouponsAt X (routeTyping X)) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X
              (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (RouteCurTD X)
              (routeM₀ X)) (Q := RouteTransportQ X) (natural := natural_stateTpT (routeTD X (routeTyping X))
                  (routeCouponsAt X (routeTyping X))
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
          refine ⟨ℓ, ?_⟩
          kernel_exact_at_goal And.intro h₁ (And.intro h₂ h₃)
      hlive := by
          intro ℓ hc hy hr
          have h := hE.symm.trans ((routeEnv_hexp X d Cp finite x).trans
            (routeEnv_closed X d Cp finite x).choose_spec.choose_spec)
          injection h with h
          injection h with h hp
          injection h with _ h
          injection h with _ h
          subst hp
          subst h
          have h₀ := live_of% Ow
          have h₃ := h₀ x (List.ofFn z) (by kernel_exact_at_goal routeDomPAt_dom X d Cp finite x _ hd)
            (by kernel_exact_at_goal ℓ) (by kernel_exact_at_goal hc) (by kernel_exact_at_goal hy)
            (by kernel_exact_at_goal hr)
          have hOE : ∀ k, 0 ≤ k → k < 0 + nWord (𝐜𝐟 x) → (𝐎𝐑 (List.ofFn z)) k = (𝐎𝐄 (List.ofFn z)) k :=
            fun k _ hk => by kernel_exact_at_goal (routeOracleExt_of_lt 𝐂₀ 𝐟 𝐜 (routeRail X) (routeTableSide X).table TT
              (HRX) (eraseDecorated (𝐏𝐟 x)) (𝐏𝐟 x) (𝐓𝐦𝐟 x) (fun m => (pairValue (routeSlotTwistR X).act
              (routeSlotTwistR X).mul (𝐖𝐨𝐟 x) (liftLeaf TT (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE
              (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) m).left) (fun l => LT.leafFlagP.run l) (𝐜𝐟 x)
              (lt_of_lt_of_eq hk (Nat.zero_add _))).symm
          erw [oracleTurns_congr (𝐜𝐟 x) 0 hOE] at h₃
          kernel_exact_at_goal h₃
      inputs := (O.hrootInL) x hE z hd hz }

/-- **The premises of the data of the entry of the route** (Lemma 14.37): the premises of the data
of an entry on every ledger whose values contain the factors of the tables `TB`. -/
structure RouteEntryOpen (ET : RouteEnvTables X) {d₀' : ℕ} (code₀' : (R₀X).Perms ↪ Fin d₀')
    (TB : RouteEntryTables X) : Type 1 where
  ledger : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hcov : ∀ c ∈ TB.F, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c),
    RouteEntryLedgerOpen X d Cp finite ET code₀' Γ k val (TB.tabs Γ k val hcov)

/-- **The data of the entry of the record of the text at the route** (Lemma 14.37): at the final
states of the replay of the design of the route, the factors of the tables `TB`, and on every covering ledger the
data of an entry from the premises `O` and the premises `Ow` of the support witness
(`RouteEntryLedgerOpen.data`). -/
def routeEntryDataOf (ET : RouteEnvTables X) {d₀' : ℕ} (code₀' : (R₀X).Perms ↪ Fin d₀')
    (Ow : RouteWitnessOpenAt X d Cp finite ET code₀') (TB : RouteEntryTables X)
    (O : RouteEntryOpen X d Cp finite ET code₀' TB) : RouteEntryData X (fun x => respellState ((routeDesignAt X d Cp
        finite).replay.run x).1) where
  F := TB.F
  hF := TB.hF
  h0 := TB.h0
  ledger := fun Γ _ _ k val hcov => (O.ledger Γ k val hcov).data Ow

end Route

end SymPlGH.Record.Direct
