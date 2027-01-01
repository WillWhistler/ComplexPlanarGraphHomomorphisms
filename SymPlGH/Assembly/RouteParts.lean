module

public import SymPlGH.Assembly.Dichotomy
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessInputs
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryInputs

/-!
# The witness and the entry of the record of the text at every entrance from their parts

Section 14, Lemmas 14.36 and 14.37. At every entrance of every even datum with
finite raw type and a conjugation with roots, the parts of a support witness program (`RouteWitnessPartsEvery`) give
the support witness programs (`routeWitnessEvery_of_parts`), and the parts of the entry of the record of the text
(`RouteEntryPartsEvery`) give its entry (`routeEntryEvery_of_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Assembly.OuterJoin

open SymPlGH.TwoSorted SymPlGH.Record.Direct

/-- **The parts of a support witness program at every entrance of every even datum** (Lemma 14.36). -/
def RouteWitnessPartsEvery : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
      ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, Nonempty (E.WitnessParts raw)

/-- **The parts of the entry of the record of the text at every entrance of every even datum** (Section 14). -/
def RouteEntryPartsEvery : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
      ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, Nonempty (E.EntryParts raw)

/-- **The support witness programs at every entrance from their parts** (`routeWitnessInputs_of_parts`). -/
theorem routeWitnessEvery_of_parts (h : RouteWitnessPartsEvery) : RouteWitnessEvery :=
  routeWitnessInputs_of_parts fun C hev raw roots E => Classical.choice (h C hev raw roots E)

/-- **The entry of the record of the text at every entrance from its parts** (`routeEntryInputs_of_parts`). -/
theorem routeEntryEvery_of_parts (h : RouteEntryPartsEvery) : RouteEntryEvery :=
  routeEntryInputs_of_parts fun C hev raw roots E => Classical.choice (h C hev raw roots E)

end SymPlGH.Assembly.OuterJoin
