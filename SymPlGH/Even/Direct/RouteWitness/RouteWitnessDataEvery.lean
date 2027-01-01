module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessPartsData
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessInputs
public import SymPlGH.Util.KernelRefl

/-!
# The parts of the support witness at every entrance of every even datum from its data

See Lemma 14.36.

At the entrance of an even datum the walks of the route run at the final states of the replay of the design of the
route, the cyclic presentation read at its tag period, and the texts are the respelled final states. The data of the
support witness there (`EvenRouteEntrance.WitnessData`, the inputs of `RouteWitnessParts.ofRouteData`) give its parts
(`EvenRouteEntrance.witnessParts_of_data`), and so at every entrance of every even datum
(`routeWitnessParts_every_of_data`).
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

/-- **The data of a support witness at the entrance of an even datum** (Lemma 14.36): `RouteWitnessData` at the
route of the entrance, at the final states of the replay of the design of the route and their respellings, the cyclic
presentation read at its tag period. -/
def EvenRouteEntrance.WitnessData (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType) : Type 1 :=
  haveI : Nonempty (Fin q) := E.nonempty
  haveI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  RouteWitnessData E.X
    (fun x => respellState ((routeDesignAt E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw)).replay.run x).1)
    (fun x => ((routeDesignAt E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw)).replay.run x).1)

/-- **The data of a support witness give its parts** at the entrance (`RouteWitnessData.parts`). -/
theorem EvenRouteEntrance.witnessParts_of_data (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType)
    (R : E.WitnessData raw) : Nonempty (E.WitnessParts raw) := by
  have : Nonempty (Fin q) := E.nonempty
  let _ : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  kernel_exact Nonempty.intro (RouteWitnessData.parts E.X R)

end Entrance

/-- **The parts of the support witness at every entrance of every even datum** (Lemma 14.36) from its data there:
the premise `RouteWitnessPartsEvery` of the witness programs. -/
theorem routeWitnessParts_every_of_data
    (data : ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, Nonempty (E.WitnessData raw)) :
    ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C,
          Nonempty (E.WitnessParts raw) :=
  fun C hev raw hroots E => (data C hev raw hroots E).elim fun R => E.witnessParts_of_data raw R

end SymPlGH.Record.Direct
