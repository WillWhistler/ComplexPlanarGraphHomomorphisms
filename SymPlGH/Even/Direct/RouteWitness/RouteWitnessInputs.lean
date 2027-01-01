module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessFam
public import SymPlGH.Even.Direct.LabelledRouteInputs

/-!
# The support witness programs at the entrances of the even data

See Lemma 14.36, read in the labelled frame of Lemmas 13.19, 13.25 and 13.27.

At the entrance of an even datum the support witness program of the record of the text
(`EvenRouteEntrance.WitnessInput`) is given by its parts at the route of the entrance, at the respelled final states of
the replay of the design of the route (`EvenRouteEntrance.WitnessParts`, `EvenRouteEntrance.witnessInput_of_parts`,
through `RouteWitnessAt.of_parts`), and so at every entrance of every even datum (`routeWitnessInputs_of_parts`).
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

/-- **The parts of a support witness program at the entrance of an even datum** (Lemma 14.36):
`RouteWitnessParts` at the route of the entrance, at the respelled final states of the replay of the design of the
route, the cyclic presentation read at its tag period. -/
def EvenRouteEntrance.WitnessParts (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType) : Type 1 :=
  haveI : Nonempty (Fin q) := E.nonempty
  haveI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  RouteWitnessParts E.X (E.st raw)

/-- **The parts of a support witness program give the support witness program** at the entrance
(`RouteWitnessAt.of_parts`). -/
theorem EvenRouteEntrance.witnessInput_of_parts (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType)
    (P : E.WitnessParts raw) : E.WitnessInput raw :=
  haveI : Nonempty (Fin q) := E.nonempty
  letI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  RouteWitnessAt.of_parts E.X _ P

end Entrance

/-- **The support witness programs at every entrance of every even datum** (Lemma 14.36) from their parts there: the
witness premise of `routeOpenInputs_of_witnessEntry`. -/
theorem routeWitnessInputs_of_parts
    (parts : ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, E.WitnessParts raw) :
    ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, E.WitnessInput raw :=
  fun C hev raw hroots E => E.witnessInput_of_parts raw (parts C hev raw hroots E)

end SymPlGH.Record.Direct
