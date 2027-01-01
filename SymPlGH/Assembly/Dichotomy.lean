module

public import SymPlGH.Assembly.OpenInputs
public import SymPlGH.Even.Direct.LabelledRouteInputs
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyOdd
public import SymPlGH.Evaluation.Odd.Record.OddSheetSupply

/-!
# The dichotomy and its decidability

Theorems A and 45.2. Both statements follow from eight results (`statements`):

* the inputs at the cut at every presentation of the normal form (`CutInputsEveryP`, Lemma 17.27), with the records
  assembly at the cut on blocks of type Q (`Ribbon.CutAssemblyQExists`) and the key sums of the balanced blocks of type
  M with odd matrix units (`Ribbon.CutKeySumsExists`, which give the assembly there by `Ribbon.cut_assembly_odd_exists`);
* the support witness and the entry of the record of the text at every entrance of every even datum
  (`RouteWitnessEvery`, `RouteEntryEvery`; Lemmas 14.36 and 14.37);
* the codes of the verification component at every cell, the parts of the complete entries and the programs of the
  cap tests at every record frame (`RNatCodesAtCells`, `RNatEntry`, `RNatCapTests`; Section 15).

Soundness and completeness of the graded odd specification hold (`sortedOdd_soundComplete`; Theorems 44.2 and 44.4).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Assembly.OuterJoin

open SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Record.Direct
open SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Odd.Record (RNatCodesAtCells RNatEntry RNatCapTests)

/-- **A support witness program of the record of the text at every entrance of every even datum** (Section 14):
at every even datum with a framed cyclic presentation of finite raw type and a conjugation with roots. -/
def RouteWitnessEvery : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
      ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, E.WitnessInput raw

/-- **The entry of the record of the text at every entrance of every even datum** (Section 14): at every even datum
with a framed cyclic presentation of finite raw type and a conjugation with roots. -/
def RouteEntryEvery : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
      ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, E.EntryInput raw

section Inputs

variable (cutInputsEveryP : CutInputsEveryP)
  (cutAssemblyQExists : Ribbon.CutAssemblyQExists) (cutKeySumsExists : Ribbon.CutKeySumsExists)
  (routeWitnessEvery : RouteWitnessEvery) (routeEntryEvery : RouteEntryEvery)
  (rnatCodesAtCells : RNatCodesAtCells) (rnatEntry : RNatEntry) (rnatCapTests : RNatCapTests)

include cutInputsEveryP cutAssemblyQExists cutKeySumsExists routeWitnessEvery routeEntryEvery rnatCodesAtCells
  rnatEntry rnatCapTests

/-- **The dichotomy and the decidability statement** (Theorems A and 45.2). -/
theorem statements : DichotomyStatement ∧ SymPlGH.Decision.DecidabilityStatement :=
  statements_of_openInputs cutInputsEveryP cutAssemblyQExists (Ribbon.cut_assembly_odd_exists cutKeySumsExists)
    (routeOpenInputs_of_witnessEntry routeWitnessEvery routeEntryEvery)
    ⟨rnatCodesAtCells, rnatEntry, rnatCapTests⟩ SymPlGH.Evaluation.Odd.Record.sortedOdd_soundComplete

/-- **The dichotomy** (Theorem A). -/
theorem dichotomy : DichotomyStatement :=
  (statements cutInputsEveryP cutAssemblyQExists cutKeySumsExists routeWitnessEvery routeEntryEvery
    rnatCodesAtCells rnatEntry rnatCapTests).1

/-- **The decidability statement** (Theorems A and 45.2). -/
theorem decidability : SymPlGH.Decision.DecidabilityStatement :=
  (statements cutInputsEveryP cutAssemblyQExists cutKeySumsExists routeWitnessEvery routeEntryEvery
    rnatCodesAtCells rnatEntry rnatCapTests).2

end Inputs

end SymPlGH.Assembly.OuterJoin
