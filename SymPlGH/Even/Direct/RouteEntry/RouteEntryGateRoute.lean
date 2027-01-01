module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryOffZ
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryRootInL
public import SymPlGH.Even.Direct.Route.RouteFamOwnersOpenRoute

/-!
# The gate of the entry of the route on every covering ledger

Lemmas 14.34, 14.36 and 14.37.

At the tables of the entries of the route (`routeEntryTables`) the gate of an entry on a covering ledger
(`RouteEntryGateIn`) is the vanishing of the lifted record off the carried positions (`routeEntry_offZ`) and the
inputs of the root at their oracle words where the positions are carried (`routeEntry_hrootInL`), at the program of
the carried positions of the entry (`routeEntryZstarP`). They rest on two readings of that program on every covering
ledger: it passes every tuple of the domain read by a labelling consistent at the lifts, agreeing with the tuple and
with a nonzero lifted record (`RouteEntryGateLive`), and where it passes, the carried positions of the compiled state
of the decorated replay hold (`RouteEntryGateCarried`); the owners of the replay flow at their lifts
(`routeFamOwnersOpen_route`). This gives the gate on every covering ledger (`routeEntryGateRoute`), the premises of
the entry of the route (`routeEntryOpenGate`) and, with the premises of the support witness, the data of the entry of
the record of the text at the route (`routeEntryDataGate`).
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
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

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
  (Ct : FramedCyclicPresentation D period) (rawt : Ct.HasFiniteRawType)

set_option quotPrecheck false
set_option hygiene false

/-- The letters of the typed names of the route at the lifts. -/
local notation "TXL" => routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The expansion of the compiled expressions of the route. -/
local notation "XX" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
/-- The number of labels of the text of the route. -/
local notation "dX" => textLabelCount (routeTDatum X)
/-- The typed core of the route. -/
local notation "𝐂" => routeTD X (routeTyping X)
/-- The untyped core of the route. -/
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The final states of the replay of the design of the route. -/
local notation "𝐩" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
/-- The readers of the letters of the route are positive. -/
local notation "𝐡𝐩" => routeReaders_pos X (routeML X)
/-- The table pieces of the letters of the route. -/
local notation "𝐓𝐏" => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  (routeTableSide X).NT.listOne
/-- The compressed programs of the walks. -/
local notation "𝐏𝐟" => routeFamPf X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite)
/-- The expressions of the walks. -/
local notation "𝐜𝐟" => routeFamCf X 𝐩 𝐡𝐩 (routeEnvS X d Cp finite)
/-- The lifted record of the route. -/
local notation "RECOF" => fun E ℓ => routeLiftRecord (routeTD X (routeTyping X)) (routePerm X)
  (routeTD_laws X (routeTyping X)) (routeDatumAt X (routeTyping X))
  (twistedResolution (routeTDatum X) (routeTwist X (routeTyping X))) (routeReaders X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) 1 E ℓ
/-- The closed expansions of the expressions of the walks. -/
local notation "𝐞𝐟" => fun x => (routeEnv_closed X d Cp finite x).choose
/-- The positions of the closed expansions of the expressions of the walks. -/
local notation "𝐩𝐬𝐟" => fun x => (routeEnv_closed X d Cp finite x).choose_spec.choose
/-- The program of the carried positions of an entry of the route on the ledger `val` paying the factors (`hval`). -/
local notation "𝐙𝐏" => routeEntryZstarP X d Cp finite ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
/-- The domain of the entry at a tuple of codes, at the input `x`. -/
local notation "𝐑𝐃" Y:max => RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (fun k ρ => ((𝐂).datum (𝐟)
    (𝐜)).LiftNatural (routeTD_laws X (routeTyping X)) (routeLiftedU (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)).dim (routeLiftedU
    (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)).σ ((routeLiftedU (𝐂) (𝐟) (𝐜) (routePerm X) (𝐂₀)).passage (routeTD_laws X
    (routeTyping X))) (routeMat (𝐂₀) (𝐟) (𝐜)) (routeTwist X (routeTyping X)) ρ k) (EvenProg.outPC (routeLiftedU (𝐂)
    (𝐟) (𝐜) (routePerm X) (𝐂₀)) (datumExpansionAt (R := (𝐂₀).datum (𝐟) (𝐜)) (𝐂₀).lo (𝐂₀.lo_dual_datum (f := 𝐟) (conj
    := 𝐜)) (routeRail X) ((routeTableSide X).table)) (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) Y

/-- **The program of the carried positions of the entries of the route passes the live tuples**
(Lemmas 14.34 and 14.36): on every covering ledger at the tables of the entries of the route, at every input and
every tuple of the domain at the expression of the walk, the program of the carried positions of the entry
(`routeEntryZstarP`) passes the tuple when a labelling consistent at the lifts, agreeing with the tuple and with a
nonzero lifted record reads it (the premise `hgate` of `routeEntry_offZ`). -/
abbrev RouteEntryGateLive : Prop :=
  ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c),
    ∀ (x : Input D) (Y : List (Fin dX)),
      RouteDom (routeReaders X) (textLabelCode (routeTDatum X)) (RouteNatural X)
        (EvenProg.outPC (TXL) (XX) (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) Y →
      ∀ ℓ, (routeTDatum X).LiftConsistentNode (routeTD_laws X (routeTyping X)) (TXL).dim (TXL).σ
          ((TXL).passage (routeTD_laws X (routeTyping X)))
          (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K))
          (routeTwist X (routeTyping X))
          (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
          (routeReaders X) 1 (𝐞𝐟 x) ℓ →
        Agrees (textLabelCode (routeTDatum X)) (routeReaders_le_textLabelCount X) (𝐞𝐟 x) ℓ (𝐩𝐬𝐟 x) Y →
        RECOF (𝐞𝐟 x) ℓ ≠ 0 → (𝐙𝐏).run (x, Y) = true

/-- **Where the program of the carried positions of the entries of the route passes, the carried positions hold**
(Lemmas 14.34, 14.36 and 14.37): on every covering ledger at the tables of the entries of the route, at every input
and every tuple of the domain passed by the program of the carried positions of the entry (`routeEntryZstarP`), the
carried positions of the compiled state of the decorated replay hold (`RouteFamCarried`; the premise `hgate` of
`routeEntry_hrootInL`). -/
abbrev RouteEntryGateCarried : Prop :=
  ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c),
    ∀ (x : Input D) (Y : List (Fin (dX))), 𝐑𝐃 Y → (𝐙𝐏).run (x, Y) = true →
      RouteFamCarried X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
        (routeEnvS X d Cp finite) x Y

variable (ET : RouteEnvTables X) {d₀' : ℕ}
  (code₀' : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin d₀')

/-- **The gate of the entry of the route on every covering ledger** (Lemmas 14.34, 14.36 and 14.37): at the program
of the carried positions of the entry (`routeEntryZstarP`), the lifted record vanishes off it (`routeEntry_offZ`, as
it passes the live tuples, `hlive`), and where it passes the inputs of the root are at their oracle words
(`routeEntry_hrootInL`, as the carried positions hold there, `hcar`, with the flows of the owners of the replay,
`routeFamOwnersOpen_route`). -/
def routeEntryGateRoute (hlive : RouteEntryGateLive X d Cp finite Ct rawt)
    (hcar : RouteEntryGateCarried X d Cp finite Ct rawt) :
    ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
      (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
      (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
        ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c),
      RouteEntryGateIn X d Cp finite Ct rawt ET code₀' Γ k val hval :=
  fun Γ _ _ k val hval => by
    refine ⟨?_, ?_⟩
    · have h := routeEntry_offZ X d Cp finite (𝐙𝐏) (hlive Γ k val hval)
      exact h
    · have h := hcar Γ k val hval
      have hown := routeFamOwnersOpen_route X d Cp finite 𝐡𝐩 (readerCount_le_textLabelCount (routeTDatum X))
        (routeML X) (fun _ => routeExtraction X)
      exact routeEntry_hrootInL X d Cp finite Ct rawt ET code₀' Γ k val hval _ hown h

end Route

end SymPlGH.Record.Direct
