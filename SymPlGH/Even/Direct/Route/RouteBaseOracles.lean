module

public import SymPlGH.Even.Direct.Route.RouteOracleExt
public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Even.Direct.Route.RouteTDReaders
public import SymPlGH.Even.Direct.Route.RouteOpenInputs
public import SymPlGH.Even.Direct.Route.RouteTextFields
public import SymPlGH.Even.Direct.Route.RouteTableSide
public import SymPlGH.Even.Direct.Route.RouteDatumFacts
public import SymPlGH.Even.Direct.Route.RouteEnvParts
public import SymPlGH.Even.Direct.NodesLiveRoute
public import SymPlGH.Even.Direct.Route.RouteLiftedU

/-!
# The oracles of the base of the walks of the route

For Lemma 14.37, at the typed datum of Lemma 14.24. At a
decorated program `P`, an expression `c` and a tuple of codes `Y`, the oracle of the base of the walk is the oracle of
the base of the route (`routeOracleExt`) at the turns `Tm` with the values of the group words `Wo` at the leaves of the
tuple and the leaf flags `leafFlag` (`routeBaseOr`); its input oracle is the typed term of the merged input turns at the
left lifts of the inputs of the word nodes (`mixSel` at `wordInOffsets`, `routeBaseIr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The typed core of the route. -/
local notation "𝐂" => routeTD X (routeTyping X)
set_option hygiene false in
/-- The untyped core of the route. -/
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "TT" => routeLiftedU 𝐂 𝐟 𝐜 (routePerm X) 𝐂₀
set_option hygiene false in
/-- The expansion of the route at its table side. -/
local notation "XE" => datumExpansionAt (R := 𝐂₀.datum 𝐟 𝐜) 𝐂₀.lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj := 𝐜))
  (routeRail X) (routeTableSide X).table
set_option hygiene false in
/-- The readers of the typed letters of the route are those of their untyped letters. -/
local notation "HRX" => routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)

/-- **The oracle of the base of a walk of the route** (Lemma 14.37) at a decorated
program `P`, an expression `c` and a tuple of codes `Y`: the oracle of the base of the route (`routeOracleExt`) at the
turns `Tm`, the values of the group words `Wo` at the leaves of the tuple and the leaf flags `leafFlag`. -/
def routeBaseOr (P : DecoProgram) (c : CExpr (𝐂₀.datum 𝐟 𝐜).signature)
    (Tm : List (ℕ × DecoSel (𝐂₀.datum 𝐟 𝐜) ℕ)) (Wo : List GroupWordNode) (leafFlag : ℕ → Bool)
    (Y : List (Fin (textLabelCount (routeTDatum X)))) : ℕ → DecoSel (routeTDatum X) (routeTDatum X).Perms :=
  routeOracleExt 𝐂₀ 𝐟 𝐜 (routeRail X) (routeTableSide X).table TT (HRX) (eraseDecorated P) P Tm
    (fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul Wo (liftLeaf TT
      (textLabelCode (routeTDatum X)) (EvenProg.outPC TT XE (eraseDecorated P)) c Y) m).left) leafFlag c

/-- **The input oracle of the base of a walk of the route** (Lemmas 14.24 and 14.37) at a decorated
program `P`, an expression `c` and a tuple of codes `Y`: at every offset the typed term (`mixSel`) of the merged input
turns `merged.1` with the values of the group words `merged.2` at the leaves of the tuple, at the left lifts of the
inputs of the word nodes (`wordInOffsets`). -/
def routeBaseIr (P : DecoProgram) (c : CExpr (𝐂₀.datum 𝐟 𝐜).signature)
    (merged : List (ℕ × DecoSel (routeRd X) ℕ) × List GroupWordNode)
    (Y : List (Fin (textLabelCount (routeTDatum X)))) : ℕ → DecoSel (routeTDatum X) (routeTDatum X).Perms :=
  fun off => mixSel TT (routeEx X).letterOf (HRX) P (merged.1.map fun p => (p.1, p.2.map
    (fun m => (pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul merged.2 (liftLeaf TT
      (textLabelCode (routeTDatum X)) (EvenProg.outPC TT (routeEx X) (eraseDecorated P)) c Y) m).left)))
    (wordInOffsets TT (routeEx X) (eraseDecorated P) c) [] off

end Route

end SymPlGH.Record.Direct
