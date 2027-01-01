module

public import SymPlGH.Assembly.RouteWitnessRemCores
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessTSgRoot
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessTSgNodes
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessTSgOne
public import SymPlGH.Even.Direct.RouteCore.RouteCoreCtxOpenRoute

/-!
# The remaining inputs of the support witness at the route of every entrance

Section 14, Lemmas 14.36 and 14.37.

On every covering ledger the segment of the terms of the support witness is that of the entry (`routeWitnessTSg`),
its congruence follows from the facts of the table of turns of the walk at the route (`routeWitnessTSgTurnsRoute`
through `routeWitnessTSgNodes`, `routeWitnessTSgRoot`, `routeWitnessTSgFacts`, `routeWitnessTSg_congruent`), and the
facts of every context are those of the context at the route on the image of its domain (`routeCoreCtxAt`). So the
remaining inputs of the support witness at the route, with the facts of the read descriptors of its island cores, come
from the rest of the remaining inputs `RouteWitnessRestL` and the facts of the visited cores `RouteCoreKcL` on every
covering ledger (`routeWitnessRemL`); at every entrance of every even datum they give the open
data of the route (`routeOpenEvery_witness`).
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

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
  (Ct : FramedCyclicPresentation D period) (rawt : Ct.HasFiniteRawType)

/-- **The segment of the terms of the support witness at the route on every covering ledger** (Lemma 14.36):
`routeWitnessTSg` at the tables of the entries on the ledger, the enumeration `routeCodeFin` and the premises of the
entry from its gate. -/
abbrev routeWitnessTSgL : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c),
    RouteWitnessTSgR X d Cp finite
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
      (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen :=
  fun Γ _ _ k val hval => routeWitnessTSg X d Cp finite
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
      (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen

/-- **The congruence of the segment of the terms at the route on every covering ledger** (Lemma 14.36,
Section 14):
`routeWitnessTSg_congruent` from the facts of the table of turns of the walk at the route
(`routeWitnessTSgTurnsRoute`). -/
theorem routeWitnessTSgCongL : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c),
    RouteWitnessTSgCongR X d Cp finite
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
      (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen
      (routeWitnessTSgL X d Cp finite Ct rawt Γ k val hval) :=
  fun Γ _ _ k val hval => routeWitnessTSg_congruent X d Cp finite
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
      (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen
    (routeWitnessTSgFacts X d Cp finite
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
      (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen
    (routeWitnessTSgRoot X d Cp finite
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
      (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen
    (routeWitnessTSgNodes X d Cp finite
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
      (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen
    (routeWitnessTSgTurnsRoute X d Cp finite
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
      (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen))))

/-- **The rest of the remaining inputs of the support witness at the route on every covering ledger**
(Lemma 14.36): `RouteWitnessRestR` at the segment of the terms of the entry. -/
abbrev RouteWitnessRestL :=
  ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c),
    RouteWitnessRestR X d Cp finite
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
      (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen
      (routeWitnessTSgL X d Cp finite Ct rawt Γ k val hval)

/-- **The facts of the visited cores of the contexts at the route on every covering ledger** (Lemma 14.36,
Section 14): `RouteCoreKcRS` at the facts of the context at the route on the image of its domain
(`routeCoreCtxAt`). -/
abbrev RouteCoreKcL :=
  ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c),
    ∀ x : Input D, RouteCoreKcRS X d Cp finite
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
      (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen x
      (routeCoreCtxAt X d Cp finite
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
      (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen x)

end Route

section Entrance

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {n : ℕ}
  {Cy : FramedCyclicPresentation D n}

/-- **The rest of the remaining inputs of the support witness at the route of an entrance** (`RouteWitnessRestL` at
the route of the entrance, the cyclic presentation read at its tag period). -/
abbrev EvenRouteEntrance.WitnessRest (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType) :=
  haveI : Nonempty (Fin q) := E.nonempty
  letI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  RouteWitnessRestL E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw) Cy.atTagPeriod
    (Cy.hasFiniteRawType_atTagPeriod raw)

/-- **The facts of the visited cores at the route of an entrance** (`RouteCoreKcL` at the route of the entrance, the
cyclic presentation read at its tag period). -/
abbrev EvenRouteEntrance.WitnessKc (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType) :=
  haveI : Nonempty (Fin q) := E.nonempty
  letI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  RouteCoreKcL E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw) Cy.atTagPeriod
    (Cy.hasFiniteRawType_atTagPeriod raw)

end Entrance

end SymPlGH.Record.Direct

namespace SymPlGH.Assembly.OuterJoin

open SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Record.Direct

end SymPlGH.Assembly.OuterJoin
