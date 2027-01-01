module

public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Assembly.SolutionOpen
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryGateRoute
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenInRoute
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryGateEnv
public import SymPlGH.Even.Direct.Route.RouteFamOwnerSorts

/-!
# The open data of the route at every entrance of every even datum

Section 14, Lemmas 14.36 and 14.37.

The numbers of the tables of the entries of the route (`routeEntryTables`) are finitely many nonzero numbers of the
field of the letters, so they are values of one faithful S-unit ledger (`exists_sUnitLedger_of_finite`). At the tables
of the entries on that ledger, their environment tables and probe tables and the enumeration of the permutations of
the datum of the route (`routeCodeFin`), the gate of the entry on every covering ledger (`routeEntryGateRoute`, from
the readings `RouteEntryGateLive` and `RouteEntryGateCarried` of the program of the carried positions) and the inputs
of the support witness from the premises of the entry on the ledger (`routeWitnessOpenInRoute`, from the domain of
the entry decided by its program (`routeDomPAt_of_dom`) and the remaining inputs `RouteWitnessRemAt`) form the open
data of the route (`routeOpenData_nonempty`). At every entrance of every even datum this is the open data of the
route of the entrance (`EvenRouteEntrance.openData_nonempty`, `routeOpenEvery_of`). Both readings of the program
of the carried positions hold at every route (`routeEntryGateLive_route`, the carried entries at their sorts by
`routeFamCarriedSorts_env`; `routeEntryGateCarried_route`), so the open
data of the route at every entrance comes from the remaining inputs of the support witness at these readings
(`RouteWitnessRemRoute`, `routeOpenEvery_route`).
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

/-- **The enumeration of the permutations of the datum of the route**: the code of a permutation of the untyped datum
of the route is its index in an enumeration of the permutations. -/
def routeCodeFin : ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)).Perms ↪ Fin (Fintype.card ((routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).Perms) :=
  (Fintype.equivFin _).toEmbedding

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
  (Ct : FramedCyclicPresentation D period) (rawt : Ct.HasFiniteRawType)

/-- **The remaining inputs of the support witness at the route on every covering ledger** (Lemma 14.36):
on every ledger paying the numbers of the tables of the entries of the route, the remaining inputs of
`routeWitnessOpenInRoute` at the tables of the entries on the ledger, the enumeration of the permutations and the
premises of the entry there from its gate (`routeEntryGateRoute`, `RouteEntryGateIn.ledgerOpen`). -/
abbrev RouteWitnessRemAt (hlive : RouteEntryGateLive X d Cp finite Ct rawt)
    (hcar : RouteEntryGateCarried X d Cp finite Ct rawt) :=
  ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
    (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c),
    PiDom (routeWitnessOpenInRoute X d Cp finite ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval)
      (routeCodeFin X)
      ((routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) hlive hcar Γ k val hval).ledgerOpen) (routeDomPAt_of_dom X d Cp finite))

/-- **The open data of the route** (Section 14; Lemmas 14.36 and 14.37): on a faithful S-unit ledger paying
the numbers of the tables of the entries of the route (`exists_sUnitLedger_of_finite`), the environment tables and the
probe tables of the entries on the ledger, the enumeration of the permutations of the datum (`routeCodeFin`), the gate
of the entry on every covering ledger at these (`routeEntryGateRoute`) and the inputs of the support witness from the
premises of the entry on the ledger (`routeWitnessOpenInRoute`). -/
theorem routeOpenData_nonempty (hlive : RouteEntryGateLive X d Cp finite Ct rawt)
    (hcar : RouteEntryGateCarried X d Cp finite Ct rawt) (Hr : RouteWitnessRemAt X d Cp finite Ct rawt hlive hcar) :
    Nonempty (RouteOpenData X d Cp finite Ct rawt) := by
  obtain ⟨S, -, Γ₀, _, _, k₀, emb, -, hmem⟩ := exists_sUnitLedger_of_finite (routeLetters X).K.K
    (routeEntryTables X d Cp finite Ct rawt).F (routeEntryTables X d Cp finite Ct rawt).hF
    (routeEntryTables X d Cp finite Ct rawt).h0
  let val₀ : ScalarLedger Γ₀ k₀ →* (routeLetters X).K.Kˣ := (S.unit (routeLetters X).K.K).subtype.comp emb
  have hval₀ : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
      ∃ g, ((val₀ g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c := fun c hc => hmem c hc
  let LT₀ := (routeEntryTables X d Cp finite Ct rawt).tabs Γ₀ k₀ val₀ hval₀
  let G := routeEntryGateRoute X d Cp finite Ct rawt LT₀.env (routeCodeFin X) hlive hcar
  have w := routeWitnessOpenInRoute X d Cp finite LT₀ (routeCodeFin X) (G Γ₀ k₀ val₀ hval₀).ledgerOpen
    (routeDomPAt_of_dom X d Cp finite) (kcast% (Hr Γ₀ k₀ val₀ hval₀))
  exact ⟨{ ET := LT₀.env, code₀' := routeCodeFin X, Pt := LT₀.Pt, witness := w, G := G }⟩

/-- **The remaining inputs of the support witness at the route** (Lemma 14.36): `RouteWitnessRemAt`
at the two readings of the program of the carried positions (`routeEntryGateLive_route`,
`routeEntryGateCarried_route`). -/
abbrev RouteWitnessRemRoute :=
  RouteWitnessRemAt X d Cp finite Ct rawt
    (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
    (routeEntryGateCarried_route X d Cp finite Ct rawt)

end Route

section Entrance

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {n : ℕ}
  {Cy : FramedCyclicPresentation D n}

/-- **The program of the carried positions passes the live tuples at the route of an entrance** (`RouteEntryGateLive`
at the route of the entrance, the cyclic presentation read at its tag period). -/
abbrev EvenRouteEntrance.GateLive (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType) : Prop :=
  haveI : Nonempty (Fin q) := E.nonempty
  letI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  RouteEntryGateLive E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw) Cy.atTagPeriod
    (Cy.hasFiniteRawType_atTagPeriod raw)

/-- **The carried positions hold where the program passes, at the route of an entrance** (`RouteEntryGateCarried` at
the route of the entrance, the cyclic presentation read at its tag period). -/
abbrev EvenRouteEntrance.GateCarried (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType) : Prop :=
  haveI : Nonempty (Fin q) := E.nonempty
  letI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  RouteEntryGateCarried E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw) Cy.atTagPeriod
    (Cy.hasFiniteRawType_atTagPeriod raw)

/-- **The remaining inputs of the support witness at the route of an entrance** (`RouteWitnessRemAt` at the route of
the entrance, the cyclic presentation read at its tag period). -/
abbrev EvenRouteEntrance.WitnessRem (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType)
    (hlive : E.GateLive raw) (hcar : E.GateCarried raw) :=
  haveI : Nonempty (Fin q) := E.nonempty
  letI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  RouteWitnessRemAt E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw) Cy.atTagPeriod
    (Cy.hasFiniteRawType_atTagPeriod raw) hlive hcar

/-- **The program of the carried positions passes the live tuples at the route of every entrance**
(`routeEntryGateLive_route`, the carried entries of the walks at their sorts by `routeFamCarriedSorts_env`). -/
theorem EvenRouteEntrance.gate_live (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType) : E.GateLive raw := by
  haveI : Nonempty (Fin q) := E.nonempty
  letI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  kernel_exact routeEntryGateLive_route E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw) Cy.atTagPeriod
    (Cy.hasFiniteRawType_atTagPeriod raw)
    (routeFamCarriedSorts_env E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw))

/-- **The carried positions hold where the program passes, at the route of every entrance**
(`routeEntryGateCarried_route`). -/
theorem EvenRouteEntrance.gate_carried (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType) :
    E.GateCarried raw := by
  haveI : Nonempty (Fin q) := E.nonempty
  letI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  kernel_exact routeEntryGateCarried_route E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw) Cy.atTagPeriod
    (Cy.hasFiniteRawType_atTagPeriod raw)

/-- **The open data of the route at an entrance** (`routeOpenData_nonempty` at the route of the entrance). -/
theorem EvenRouteEntrance.openData_nonempty (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType)
    (hlive : E.GateLive raw) (hcar : E.GateCarried raw) (Hr : E.WitnessRem raw hlive hcar) :
    Nonempty (E.OpenData raw) := by
  haveI : Nonempty (Fin q) := E.nonempty
  letI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  kernel_exact routeOpenData_nonempty E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw) Cy.atTagPeriod
    (Cy.hasFiniteRawType_atTagPeriod raw) hlive hcar Hr

end Entrance

end SymPlGH.Record.Direct

namespace SymPlGH.Assembly.OuterJoin

open SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Record.Direct

/-- **The open data of the route at every entrance of every even datum** (Lemmas 14.36 and 14.37): at every entrance of
every even datum, from the two readings of the program of the carried positions of the entry (`hlive`, `hcar`), the
remaining inputs of the support witness (`Hr`) at the route of the entrance (`EvenRouteEntrance.openData_nonempty`). -/
theorem routeOpenEvery_of
    (hlive : ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, E.GateLive raw)
    (hcar : ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, E.GateCarried raw)
    (Hr : ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period) (hev : FramedCyclicPresentation.IsEvenDatum D period)
        (raw : C.HasFiniteRawType) (hroots : D.ConjugationRoots) (E : EvenRouteEntrance D C),
          E.WitnessRem raw (hlive C hev raw hroots E) (hcar C hev raw hroots E)) :
    RouteOpenEvery :=
  fun C hev raw hroots E => E.openData_nonempty raw (hlive C hev raw hroots E) (hcar C hev raw hroots E)
    (Hr C hev raw hroots E)

/-- **The open data of the route at every entrance of every even datum** (Lemmas 14.36 and 14.37):
`routeOpenEvery_of` at
the two readings of the program of the carried positions at every route (`EvenRouteEntrance.gate_live`,
`EvenRouteEntrance.gate_carried`), from the remaining inputs of the support witness (`Hr`) at the route of every
entrance. -/
theorem routeOpenEvery_route
    (Hr : ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C,
          E.WitnessRem raw (E.gate_live raw) (E.gate_carried raw)) :
    RouteOpenEvery :=
  routeOpenEvery_of (fun _ _ raw _ E => E.gate_live raw) (fun _ _ raw _ E => E.gate_carried raw) Hr

end SymPlGH.Assembly.OuterJoin
