module

public import SymPlGH.Even.Direct.LabelledRouteDataAt
public import SymPlGH.Even.Direct.Route.RouteTableUntwisted

/-!
# The statements of the route at every entrance of an even datum

Theorem 14.1 and Lemmas 14.34, 14.36 and 14.37, read in the
labelled frame of Lemma 14.34.

At the entrance of an even datum the statements of the route (`RouteOpenInputs`) are read at the respelled final
states of the replay of the design of the route, the cyclic presentation at its tag period. Every word node of the
table of the route is untwisted at the typed letters (`routeTableSide_untwisted`), so the statements hold at the
entrance once the record of the text has a support witness program there (`EvenRouteEntrance.WitnessInput`,
Lemma 14.36) and its entry on every faithful S-unit ledger containing finitely many nonzero factors
(`EvenRouteEntrance.EntryInput`, Lemma 14.37): `EvenRouteEntrance.openInputs_of`. At every entrance of every even
datum this gives the statements of the route (`routeOpenInputs_of_witnessEntry`), so the input `labelled` of the
statements (`labelled_of_witnessEntry`).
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

section Entrance

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {n : ℕ}
  {Cy : FramedCyclicPresentation D n}

/-- **The respelled final states of the replay of the design of the route at the entrance of an even datum**, the
cyclic presentation read at its tag period (`routeStOf`). -/
def EvenRouteEntrance.st (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType) : Input D → MacroState :=
  haveI : Nonempty (Fin q) := E.nonempty
  haveI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  routeStOf E.X Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw)

/-- **A support witness program of the record of the text at the entrance of an even datum**
(Lemma 14.36): `RouteWitnessAt` at the route of the entrance, at the respelled final states of the replay of the
design of the route, the cyclic presentation read at its tag period. -/
def EvenRouteEntrance.WitnessInput (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType) : Prop :=
  haveI : Nonempty (Fin q) := E.nonempty
  haveI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  RouteWitnessAt E.X (E.st raw)

/-- **The entry of the record of the text at the entrance of an even datum** (Lemma 14.37):
`RouteEntryAt` at the route of the entrance, at the respelled final states of the replay of the design of the route,
the cyclic presentation read at its tag period. -/
def EvenRouteEntrance.EntryInput (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType) : Prop :=
  haveI : Nonempty (Fin q) := E.nonempty
  haveI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  RouteEntryAt E.X (E.st raw)

set_option maxHeartbeats 2000000 in
/-- **The statements of the route at the entrance of an even datum** (Lemma 14.38): every word node of the table of the
route is untwisted at the typed letters (`routeTableSide_untwisted`; Lemmas 14.13 and 14.34),
with the support witness and the entry of the record of the text at the entrance. -/
theorem EvenRouteEntrance.openInputs_of (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType)
    (witness : E.WitnessInput raw) (entry : E.EntryInput raw) : E.OpenInputs raw :=
  haveI : Nonempty (Fin q) := E.nonempty
  @RouteOpenInputs.mk q E.nonempty _ _ _ _ _ _ _ _ _ _ E.X E.fintype E.decEq (Classical.decEq _) _ Cy.atTagPeriod
    (Cy.hasFiniteRawType_atTagPeriod raw) (routeTableSide_untwisted E.X) witness entry

end Entrance

/-- **The statements of the route at every entrance of every even datum** (Lemma 14.38): from the
support witness and the
entry of the record of the text at every entrance of every even datum with finite raw type and a conjugation with
roots (`EvenRouteEntrance.openInputs_of`). -/
theorem routeOpenInputs_of_witnessEntry
    (witness : ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, E.WitnessInput raw)
    (entry : ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, E.EntryInput raw) :
    ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, E.OpenInputs raw :=
  fun C even raw roots E => E.openInputs_of raw (witness C even raw roots E) (entry C even raw roots E)

end SymPlGH.Record.Direct
