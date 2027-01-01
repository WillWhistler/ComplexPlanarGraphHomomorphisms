module

public import SymPlGH.Util.KernelRw
public import SymPlGH.Even.Direct.Route.RouteKeyKBounds
public import SymPlGH.Even.Direct.Compile.CompileProgramRoute
public import SymPlGH.Evaluation.Odd.Record.RouteIdTables
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupleOpen
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDataOf
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessDataRoute
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkLeafParts
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkCondsB
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkStripFits
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryEnvBase
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryShort
public import SymPlGH.Even.Direct.Route.RouteIslandHandleL
public import SymPlGH.Even.Direct.Route.RouteOracleExt
public import SymPlGH.Even.Direct.Route.RouteBaseOracle
public import SymPlGH.Even.Direct.Lifted.LiftedElimTensor
public import SymPlGH.Even.Direct.Route.RouteFamIr
public import SymPlGH.Even.Direct.Route.RouteBaseOracles
public import SymPlGH.Even.Direct.TD.TDStripProg
public import SymPlGH.Even.Direct.TD.TDKfOutputs
public import SymPlGH.Even.Direct.Route.RouteHandleShapeW
public import SymPlGH.Even.Direct.Route.RouteLocLabelsP
public import SymPlGH.Even.Direct.Route.RouteProbeCapW
public import SymPlGH.Even.Direct.Route.RouteIslandTablesL
public import SymPlGH.Even.Direct.Route.RouteEnvLCongr
public import SymPlGH.Even.Direct.Route.RouteKeptExpansion
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryIslandForms
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryNamed
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryLeafTies
public import SymPlGH.Even.Direct.Typed.TypedCoreTokens
public import SymPlGH.Even.Direct.Route.RouteOccReadText
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryOracleAt
public import SymPlGH.Even.Direct.Route.RouteLeafTD
public import SymPlGH.Even.Direct.Route.RouteLeafTablesTD
public import SymPlGH.Even.Direct.Route.RouteTDTransportFamily
public import SymPlGH.Even.Direct.TD.TDFallbackTables
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryBaseTabs
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryInputOracle
public import SymPlGH.Even.Direct.Route.RouteIslandTablesKL
public import SymPlGH.Even.Direct.Route.RouteNodesCores
public import SymPlGH.Even.Direct.Route.RouteFlowCores
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryCoreTabs
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryRootFit
public import SymPlGH.Even.Direct.Route.RouteFamCore
public import SymPlGH.Even.Direct.Route.RouteRecipeOIAt
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupleAt
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryCarries
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomP
public import SymPlGH.Even.Direct.RouteStrip.RouteStripRefAt
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryStripRef
public import SymPlGH.Even.Direct.OracleFitsAnd
public import SymPlGH.Even.Direct.CapsOffRailsRoute
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryCapFit
public import SymPlGH.Even.Direct.Typed.TypedHandleWalk
public import SymPlGH.Even.Direct.Route.RouteTableLines
public import SymPlGH.Even.Direct.Typed.TypedHandleWalkRoute
public import SymPlGH.Even.Direct.Route.RouteHandleCarries
public import SymPlGH.Even.Direct.Route.RouteHandleBanks
public import SymPlGH.Even.Direct.Route.RouteTransportNodes
public import SymPlGH.Even.Direct.StripDualStarts
public import SymPlGH.Even.Direct.Route.RouteTableWords
public import SymPlGH.Even.Direct.Route.RouteLeafFits
public import SymPlGH.Even.Direct.RouteStrip.RouteStripWords
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryKfOut
public import SymPlGH.Even.Direct.RouteStrip.RouteStripInputLift
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryStripOut
public import SymPlGH.Even.Direct.Route.RouteQtTable
public import SymPlGH.Even.Direct.Route.RouteTermTables
public import SymPlGH.Even.Direct.RouteCore.RouteCoreFlows
public import SymPlGH.Even.Direct.Route.RouteInputShape
public import SymPlGH.Even.Direct.Route.RouteTableUntwisted
public import SymPlGH.Even.Direct.RouteCore.RouteCoreHandles
public import SymPlGH.Even.Direct.Route.RouteRetypeRefs
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryHPAt
public import SymPlGH.Even.Direct.Route.RouteKeptSlotLabels
public import SymPlGH.Even.Direct.Route.RouteKeptExpansion
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryLeafNodes
public import SymPlGH.Even.Direct.Route.RouteIslandDataL
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomAt
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomR
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkLetters
public import SymPlGH.Even.Direct.Even.EvenDatumPrincipal

/-!
# The data of the entry of the record of the text at the route

Lemmas 14.36 and 14.37, read in the labelled frame of Section 14.

On a ledger the tables of an entry of the route (`RouteEntryLedgerTables`: the tables of the island evaluation, the
programs of the leaves, the fallbacks of the cups and the caps, the transports and the letters, with the tables of
the environment, `RouteEntryLedgerTables.env`) are chosen on the ledgers whose values contain a finite set of nonzero
factors (`RouteEntryTables`). At the final states of the replay of the design of the route the data of an entry on a
covering ledger (`RouteEntryLedgerData`) are the lines of the route, its typed letters and twists, its coupons and
transports, the environment of the walks `routeEnvIn` over the tables of the ledger, and at every tuple of the domain
the decorated program, expression, start marks and reading of the walk of the input, the oracles of the base of the
walk (`routeOracleExt` at the turns, `mixSel` at the inputs: the oracle values at the offsets of the word nodes and
the terms of the oracle tables above them), the condition of the walk with the strip oracle values at these oracles and
the laws of the walk at the tuple (`routeQt_tdWalkLaws`); the fits and the turns at the root are those of the support
witness at the offsets of the word nodes (`oracleFits_congr`, `oracleTurns_congr`, `routeOracleExt_of_lt`); the
remaining fields are the premises `RouteEntryLedgerOpen`. This gives the data of the entry (`routeEntryDataOf`).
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

set_option maxHeartbeats 5000000 in
set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- **The tables of an entry of the route on a ledger** (Lemma 14.37): the tables of the island
evaluation at the Morita lines of the route on the ledger, the carrying coupons of their leaves, and the programs of
the leaves, the cups, the caps, the transports, the lifts of the letters, the letters and the leaf flags, with the
expression of the base, the probe tables, whose representatives span distinct lines and whose read rows lie in the
lines of the tables, and the read tables; the first
slots of the environment are the slot `0` (`routeFamSlot0`). -/
structure RouteEntryLedgerTables (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ) : Type 1 where
  Tb : EvenTables (routeML X) (routeML_size_pos X) (ScalarLedger Γ k) val
  carries : Fin (routeTDatum X).signature.coupons → Bool
  Gl : List ℕ
  trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB
  leafP : Program ((routeTDatum X).Perms × SelWord (routeTDatum X)) (Fin (routeML X).blocks → Tb.Entry)
    (prodBitEncoding permsBits swBits) (colBits Tb (EvenProg.scalarLedgerOps Γ k))
  LK : ℕ
  cupFbP : Program (Word × (routeTDatum X).Perms × SelWord (routeTDatum X) × Fin (routeML X).blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding (routeML X).blocks)))) (eBits Tb (EvenProg.scalarLedgerOps Γ k))
  capFbP : Program (Word × (routeTDatum X).Perms × SelWord (routeTDatum X) × SelWord (routeTDatum X) ×
      Fin (routeML X).blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (prodBitEncoding swBits (finBitEncoding (routeML X).blocks))))) (eBits Tb (EvenProg.scalarLedgerOps Γ k))
  clP : Program ℕ (Fin (routeTDatum X).letters) NB (finBitEncoding (routeTDatum X).letters)
  trFbP : Program (Word × ℕ × (routeTDatum X).Perms × SelWord (routeTDatum X) × Fin (routeML X).blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding (routeML X).blocks))))) (eBits Tb (EvenProg.scalarLedgerOps Γ k))
  FbW : ℕ
  Ks : ℕ
  K : ℕ
  tlP : Program (Letter × Equiv.Perm (ClassVariant D DL DR C)) Letter
    (prodBitEncoding PB (liftBits (Equiv.Perm (ClassVariant D DL DR C)))) PB
  htl : ∀ x l, tlP.run (x, l) = routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X) x l
  loProgram : Program Letter (Fin (routeRd X).letters) letterBits (finBitEncoding (routeRd X).letters)
  leafFlagP : Program ℕ Bool NB BB
  c₀ : CExpr (routeTDatum X).signature
  Pt : ProbeTables (routeML X) (routeML_size_pos X) (ScalarLedger Γ k) val
  Rd : ReadTables Pt Tb
  hred : ReducedLinesP Pt.rep
  hreadRows : ∀ (x : Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a))
    (c : Fin (routeML X).blocks) (r : Fin Pt.n),
    InLines Tb.rep ((routeML X).readRow (routeML_size_pos X) [x] rfl c (Pt.rep r))

variable {X} in
/-- **The tables of the environment of an entry on a ledger** (`RouteEnvTables` at the Morita lines of the route, the
scalar ledger and its operations). -/
def RouteEntryLedgerTables.env {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) : RouteEnvTables X where
  lawsE := routeTD_laws X (routeTyping X)
  ME := routeML X
  hsizeE := routeML_size_pos X
  Λ := ScalarLedger Γ k
  instΛ := inferInstance
  val := val
  Tb := LT.Tb
  LB := EvenProg.scalarLedgerOps Γ k
  Gl := LT.Gl
  trProgram := LT.trProgram
  leafP := LT.leafP
  LK := LT.LK
  cupFbP := LT.cupFbP
  capFbP := LT.capFbP
  clP := LT.clP
  trFbP := LT.trFbP
  FbW := LT.FbW
  Ks := LT.Ks
  K := LT.K
  tlP := LT.tlP
  htl := LT.htl
  slot0 := routeFamSlot0 X (routeReaders_pos X (routeML X))
  loProgram := LT.loProgram
  leafFlagP := LT.leafFlagP
  c₀ := LT.c₀

/-- **The tables of the entries of the route** (Lemma 14.37): a finite set of nonzero factors of the
record field, and the tables of an entry on every ledger whose values contain them. -/
structure RouteEntryTables : Type 1 where
  F : Set (routeLetters X).K.K
  hF : F.Finite
  h0 : (0 : (routeLetters X).K.K) ∉ F
  tabs : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ),
    (∀ c ∈ F, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) → RouteEntryLedgerTables X Γ k val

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

/-- **The caps of the expression of the walk of the route outside its island cores close words off the rails**
(Lemmas 14.36 and 14.37): those of the compressed expression of the respelled final state
(`routeCompress_capsOffRailsC`), with their ports moved to the compressed program of the walk
(`capsOffRailsC_mapAddr`, `routeEnv_hc`). -/
theorem routeEntry_capsOffRailsC (x : Input D) :
    CExpr.CapsOffRailsC (isIslandC (coreCloseL (routeIslandKinds X))) (eraseDecorated (𝐏𝐟 x)) (routeRail X)
      (𝐜𝐟 x) := by
  have hm : 𝐜𝐟 x = (routeDecoExpr X (((routeDesignAt X d Cp finite).replay.run x).1)).mapAddr
      (fun q => (KeyRuns.phiOf (KeyRuns.phiTableW (fun _ => routeRecipeDatum X ((routeDesignAt X d Cp
        finite).replay.run x).1) (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
        (KeyRuns.slpChains (respellState ((routeDesignAt X d Cp finite).replay.run x).1)
          (routeEnvS X d Cp finite x))
        (routeRecipeDatum X ((routeDesignAt X d Cp finite).replay.run x).1).cuts) q.1, q.2)) := by
    unfold routeFamCf
    exact routeExpr_decoFinalW X ((routeDesignAt X d Cp finite).replay.run x).1 𝐡𝐩 _
  rw [hm]
  have hc := routeEnv_hc X d Cp finite x
  exact capsOffRailsC_mapAddr (routeRail X) _ _ (by kernel_exact hc)
    (routeCompress_capsOffRailsC X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
      (route_shapes_at X d Cp finite x) (coreCloseL (routeIslandKinds X))
      (fun l h => by
        rwa [(routeTable X (routeTyping X)).coreClose_eq_coreCloseL (routeCoreNodup X (routeTyping X))] at h))


attribute [local instance] routeLabelsFintype
set_option genInjectivity false
set_option genSizeOfSpec false

include d Cp finite in
/-- **The block program of the probe tables of an entry of the route on a ledger** (Lemmas 14.36 and 14.37): the
probe block program of the tables of the ledger at the probe tables, with the local and strip labels of the route
and the local, leaf and strip value programs of the probe tables. -/
def routeEntryBlkPL {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) :=
  𝐁𝐋𝐊 LT.Pt

/-- The block program of the probe tables of the ledger tables `LT`. -/
local notation "𝐁𝐊" => routeEntryBlkPL X d Cp finite LT

include d Cp finite in
/-- **The column program of the island evaluation of an entry of the route on a ledger** (Lemmas 14.36 and 14.37):
the island column program of the tables of the ledger at the identity and empty tables of the lines, the island hook
of the route on the probe tables and the moves of the lifts. -/
def routeEntryIslColTD {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ} (LT : RouteEntryLedgerTables X Γ k val) {d₀' : ℕ}
    (code₀' : (R₀X).Perms ↪ Fin d₀') :=
  islandColTD ((LT.Tb)) ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((dX)) ((TX)) ((routeReaders X)) ((HRX))
    ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)) ((EvenProg.letTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL
    X).idLetterE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X))
    LT.Tb))) ((EvenProg.emptyTabProgram LT.Tb (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders
    X) (HRX) (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb))) ((max (EvenProg.letWB LT.Tb
    (EvenProg.scalarLedgerOps Γ k) (routeReaders X) (HX) ((routeWL X).idLetterE (TX) (routeReaders X) (HRX)
    (R₀X).signature (routeMat 𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)) (EvenProg.emptyWB LT.Tb
    (EvenProg.scalarLedgerOps Γ k) (HX) ((routeWL X).idEmptyE (TX) (routeReaders X) (HRX) (R₀X).signature (routeMat
    𝐂₀ 𝐟 𝐜) (routeTwist X (routeTyping X)) LT.Tb)))) (EvenProg.liftInPP (EvenProg.elLRecs ((LT.Tb))
    ((EvenProg.scalarLedgerOps Γ k)) ((LT.Gl)) ((R₀X)) ((HX)) ((dX)))) ((routeIslPL LT.Tb (EvenProg.scalarLedgerOps
    Γ k) LT.Gl (R₀X) (dX) (TX) (routeReaders X) (HRX) 𝐮𝐧 𝐡𝐮𝐧 𝔞 LT.Pt LT.Rd code₀' (routeLocLP (routeTable X
    (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeStripLP (routeTable X (routeTyping X))
    (routeTable X (routeTyping X)).islandLabel) (probeFoldCL (routeTDatum X) LT.Pt (EvenProg.scalarLedgerOps Γ k)
    (HX) 0 (EvenProg.progOutC (𝐁𝐊)) (EvenProg.progOutE (𝐁𝐊)) * 3 ^ probeFoldEL (routeTDatum X) LT.Pt
    (EvenProg.scalarLedgerOps Γ k) (HX) 0 (EvenProg.progOutC (𝐁𝐊)) (EvenProg.progOutE (𝐁𝐊))) (probeFoldEL
    (routeTDatum X) LT.Pt (EvenProg.scalarLedgerOps Γ k) (HX) 0 (EvenProg.progOutC (𝐁𝐊)) (EvenProg.progOutE (𝐁𝐊)))
    (𝐋𝐎𝐂 LT.Pt) (𝐋𝐅𝐇 LT.Pt) (𝐒𝐕𝐏 LT.Pt))) (moveRtProgram ((TX)) ((routeReaders X)) ((HRX)) ((𝐮𝐧)) ((𝐡𝐮𝐧)) ((𝔞)))

/-- The column program of the island evaluation at the ledger tables `LT`. -/
local notation "𝐈𝐂" => routeEntryIslColTD X d Cp finite LT code₀'


end Route

end SymPlGH.Record.Direct
