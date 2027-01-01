module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryVisitEnv

/-!
# The environment of an entry of the route at the codes of a tuple

See Lemma 14.37.

The turn and input oracles, the start reading, the slot values and the lifts of the data of an entry at a tuple are
those of the walk at the codes of the tuple, so the reading of the data is the typed reading of the walk there
(`routeEntry_DTX`). The nine facts of the environment read by the probe entry of a bent transport then hold at that
reading and those oracles (`routeEntry_transportAtCodes`), at every tuple of a domain of valid codes, with total value
and slot-bound families (`routeEntry_transportOnCodes`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000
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
local notation "TEnv" => (EvenProg.envLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (TX) (XE)
  (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X))
  𝔞 code₀').run ((routeEnvIn X d Cp finite LT.env).run (x, List.ofFn z))
local notation "TTr" => stateTrT (routeKeyData X (routeTyping X)) (routePerm X) (RouteCurTD X) (routeM₀ X)

/-- **The turn oracle of the data of an entry at a tuple is the turn oracle of the entry at its codes.** -/
theorem routeEntry_OrEq : (O.tupData x hE z hd).Or = 𝐎𝐄 (List.ofFn z) := by
  simp only [RouteEntryLedgerOpen.tupData, RouteEntryTupleOpen.data]
/-- **The input oracle of the data of an entry at a tuple is the input oracle of the entry at its codes.** -/
theorem routeEntry_IrEq : (O.tupData x hE z hd).Ir = 𝐈𝐄 (List.ofFn z) := by
  simp only [RouteEntryLedgerOpen.tupData, RouteEntryTupleOpen.data]
/-- **The start reading of the data of an entry at a tuple is the start reading of the walk at its codes.** -/
theorem routeEntry_D₀Eq : (O.tupData x hE z hd).D₀ = 𝐃₀𝐟 x (List.ofFn z) := by
  simp only [RouteEntryLedgerOpen.tupData, RouteEntryTupleOpen.data]
/-- **The slot values of the data of an entry at a tuple are the left values of the leaves at its codes.** -/
theorem routeEntry_vzEq : (O.tupData x hE z hd).vz = fun h => (pairValue (routeSlotTwistR X).act
      (routeSlotTwistR X).mul (𝐖𝐬𝐟 x) (liftLeaf (TX) (textLabelCode (routeTDatum X))
        (EvenProg.outPC (TX) XE (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) (List.ofFn z)) h).left := by
  simp only [RouteEntryLedgerOpen.tupData, RouteEntryTupleOpen.data]
/-- **The lifts of the data of an entry at a tuple are the lifts of the walk.** -/
theorem routeEntry_κEq : (O.tupData x hE z hd).κ =
    routeKappaL (TX) XE (eraseDecorated (𝐏𝐟 x)) (𝐜𝐟 x) (𝐦𝐤𝐟 x) (𝐖𝐬𝐟 x) (𝐏𝐟 x) := by
  simp only [RouteEntryLedgerOpen.tupData, RouteEntryTupleOpen.data]

/-- **The reading of the data of an entry at a tuple is the typed reading of the walk at its codes.** -/
theorem routeEntry_DTX :
    tdReading (O.tupData x hE z hd).D₀ (routeTD X (routeTyping X)).lo
      (routeUntyped X (routeTyping X)) (routeUntyped_readerCount X (routeTyping X) 𝐟 𝐜)
      (O.tupData x hE z hd).vz (O.tupData x hE z hd).P₁ 𝔞 (O.tupData x hE z hd).κ
    = 𝐃𝐓 (List.ofFn z) := by
  rw [routeEntry_D₀Eq X d Cp finite O x hE z hd, routeEntry_vzEq X d Cp finite O x hE z hd,
      routeEntryTupData_P₁ X d Cp finite O x hE z hd, routeEntry_κEq X d Cp finite O x hE z hd]
  rfl

/-- **The environment of an entry at the frames of a transport visit, at the reading and the oracles of the walk
at the codes of the tuple** (Lemma 14.37). -/
theorem routeEntry_transportAtCodes :
    let t := O.tupData x hE z hd
    let tp := TTp
    let dr := 𝐃𝐓 (List.ofFn z)
    let e := TEnv
    e.2.2.1.1.1 = (tp, lensOf tp, t.vals) ∧
    DCtx.Fits (tp, lensOf tp, t.vals) dr ∧
    (∀ j, e.2.2.1.1.2.1.getD j emptySlots =
      wordSlots t.Ks dr ((tp).word j)) ∧
    1 ≤ t.Ks ∧
    e.2.2.1.2.length = (tp).length ∧
    (∀ j, j < (tp).length → ntAt e.2.2.1.1.2.2.1 j = sumTab LT.Gl (wordSum (TTr) dr ((tp).word j))) ∧
    (∀ off, otAt e.2.2.2.2.1 off = ((𝐎𝐄 (List.ofFn z)) off).tokens) ∧
    (∀ off, otAt e.2.2.2.2.2 off = ((𝐈𝐄 (List.ofFn z)) off).tokens) ∧
    (∀ off, NoDupRef ((𝐎𝐄 (List.ofFn z)) off)) := by
  intro t tp dr e
  dsimp only [dr]
  rw [← routeEntry_DTX X d Cp finite O x hE z hd, ← routeEntry_OrEq X d Cp finite O x hE z hd,
      ← routeEntry_IrEq X d Cp finite O x hE z hd]
  with_reducible exact routeEntry_transportEnvironment X d Cp finite O x hE z hd

include O hE in
/-- **The environment of an entry at the frames of a transport visit on a domain of tuples**
(Lemma 14.37): the nine facts
at every tuple of the domain, at the reading and the oracles of the walk at its codes, with the values and the slot
bound of the data as total families. -/
theorem routeEntry_transportOnCodes {Z : Type} (Dz : Z → Prop) (codes : Z → Fin ps.length → Fin (dX))
    (hd : ∀ z, Dz z → (routeDomPAt X d Cp finite).run (x, List.ofFn (codes z)) = true) :
    ∃ (vals : Z → List (routeTDatum X).Perms) (Ks : Z → ℕ), ∀ z, Dz z →
    let tp := TTp
    let dr := 𝐃𝐓 (List.ofFn (codes z))
    let e := (EvenProg.envLP LT.Tb (EvenProg.scalarLedgerOps Γ k) LT.Gl (TX) (XE)
      (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X)) (textLabelCode (routeTDatum X))
      𝔞 code₀').run ((routeEnvIn X d Cp finite LT.env).run (x, List.ofFn (codes z)))
    e.2.2.1.1.1 = (tp, lensOf tp, vals z) ∧
    DCtx.Fits (tp, lensOf tp, vals z) dr ∧
    (∀ j, e.2.2.1.1.2.1.getD j emptySlots =
      wordSlots (Ks z) dr ((tp).word j)) ∧
    1 ≤ (Ks z) ∧
    e.2.2.1.2.length = (tp).length ∧
    (∀ j, j < (tp).length → ntAt e.2.2.1.1.2.2.1 j = sumTab LT.Gl (wordSum (TTr) dr ((tp).word j))) ∧
    (∀ off, otAt e.2.2.2.2.1 off = ((𝐎𝐄 (List.ofFn (codes z))) off).tokens) ∧
    (∀ off, otAt e.2.2.2.2.2 off = ((𝐈𝐄 (List.ofFn (codes z))) off).tokens) ∧
    (∀ off, NoDupRef ((𝐎𝐄 (List.ofFn (codes z))) off)) := by
  classical
  let vals := fun z => if hz : Dz z then (O.tupData x hE (codes z) (hd z hz)).vals else []
  let Ks := fun z => if hz : Dz z then (O.tupData x hE (codes z) (hd z hz)).Ks else 1
  refine ⟨vals, Ks, ?_⟩
  intro z hz tp dr e
  dsimp only [vals, Ks]
  rw [dite_eq_left hz, dite_eq_left hz]
  with_reducible exact routeEntry_transportAtCodes X d Cp finite O x hE (codes z) (hd z hz)

end Route
end SymPlGH.Record.Direct
