module

public import SymPlGH.Assembly.RouteWitnessEvery

/-!
# The facts of the visited cores at the route of every entrance

Section 14, Lemmas 14.36 and 14.37.

On every covering ledger the facts of the visited cores of every context at the route are those of the context on
the image of its domain (`routeCoreKcAt`): `routeCoreKcL_route`, at every entrance `EvenRouteEntrance.witnessKc`. So
the open data of the route at every entrance of every even datum comes from the rest of the remaining inputs of the
support witness alone (`routeOpenEvery_rest`).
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

/-- **The facts of the visited cores of the contexts at the route on every covering ledger** (Lemma 14.36,
Section 14): `routeCoreKcAt` at the tables of the entries on the ledger, the enumeration `routeCodeFin` and the
premises of the entry from its gate. -/
def routeCoreKcL_route : RouteCoreKcL X d Cp finite Ct rawt :=
  fun Γ _ _ k val hval x => routeCoreKcAt X d Cp finite
      ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
      (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt
          (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen x

end Route

section Entrance

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {n : ℕ}
  {Cy : FramedCyclicPresentation D n}

set_option maxHeartbeats 3000000 in
/-- **The facts of the visited cores at the route of an entrance** (`routeCoreKcL_route` at the route of the
entrance, the cyclic presentation read at its tag period). -/
def EvenRouteEntrance.witnessKc (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType) : E.WitnessKc raw := by
  haveI : Nonempty (Fin q) := E.nonempty
  letI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  kernel_exact routeCoreKcL_route E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw) Cy.atTagPeriod
    (Cy.hasFiniteRawType_atTagPeriod raw)

end Entrance

end SymPlGH.Record.Direct

namespace SymPlGH.Assembly.OuterJoin

open SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Record.Direct

end SymPlGH.Assembly.OuterJoin
