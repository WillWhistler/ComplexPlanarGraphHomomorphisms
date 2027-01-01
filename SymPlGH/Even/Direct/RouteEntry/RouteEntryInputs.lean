module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryAt
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryWalk
public import SymPlGH.Even.Direct.LabelledRouteInputs

/-!
# The entry of the record of the text at the entrances of the even data

Lemma 14.37, read in the labelled frame of
Section 14.

The entry of the record of the text at the respelled final states of the replay of the design of the route
(`RouteEntryAt`) is given by its parts (`RouteEntryParts`): a finite set of nonzero factors and, on every ledger whose
values contain them, the programs and facts of an entry on that ledger (`RouteEntryLedger`), whose walk facts at the
relift are those of `TDLegWalk.ofKRRS`. So the parts give the entry (`RouteEntryAt.of_parts`, from
`RouteEntryAt.of_tdEntry_final`), at the entrance of an even datum (`EvenRouteEntrance.EntryParts`,
`EvenRouteEntrance.entryInput_of_parts`), and at every entrance of every even datum (`routeEntryInputs_of_parts`): the
entry premise of `routeOpenInputs_of_witnessEntry`.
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

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The parts of the entry of the record of the text at the states of the inputs** (Lemma 14.37):
a finite set of nonzero factors of the record field, and on every ledger whose values contain them the programs and
facts of an entry on that ledger (`RouteEntryLedger`). -/
structure RouteEntryParts (st : Input D → MacroState) : Type 1 where
  F : Set (routeLetters X).K.K
  hF : F.Finite
  h0 : (0 : (routeLetters X).K.K) ∉ F
  ledger : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
    (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ),
    (∀ c ∈ F, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) → RouteEntryLedger X st Γ k val

variable [DecidableEq (routeLetters X).K.K] {n : ℕ} (Cp : FramedCyclicPresentation D n)
  (finite : Cp.HasFiniteRawType)

/-- **The parts of the entry give the entry of the record of the route at the respelled final states of the replay
of its design** (Lemma 14.37; `RouteEntryAt.of_tdEntry_final`). -/
theorem RouteEntryAt.of_parts
    (Pt : RouteEntryParts X fun x => respellState ((routeDesignAt X 0 Cp finite).replay.run x).1) :
    RouteEntryAt X fun x => respellState ((routeDesignAt X 0 Cp finite).replay.run x).1 :=
  RouteEntryAt.of_tdEntry_final X Cp finite Pt.F Pt.hF Pt.h0 Pt.ledger

/-- **The parts of the entry give the entry of the record of the route at the respelled final states of the replay of
its design** (Lemma 14.37; `RouteEntryAt.of_tdEntry_final`), at `routeStOf`. -/
theorem RouteEntryAt.of_partsSt (Pt : RouteEntryParts X (routeStOf X Cp finite)) :
    RouteEntryAt X (routeStOf X Cp finite) :=
  RouteEntryAt.of_tdEntry_final X Cp finite Pt.F Pt.hF Pt.h0 Pt.ledger

end Route

section Entrance

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {n : ℕ}
  {Cy : FramedCyclicPresentation D n}

/-- **The parts of the entry of the record of the text at the entrance of an even datum**
(Lemma 14.37): `RouteEntryParts` at the route of the entrance, at the respelled final states of the replay of the design
of the route, the cyclic presentation read at its tag period. -/
def EvenRouteEntrance.EntryParts (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType) : Type 1 :=
  haveI : Nonempty (Fin q) := E.nonempty
  haveI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  RouteEntryParts E.X (E.st raw)

/-- **The parts of the entry give the entry of the record of the text** at the entrance of an even datum
(`RouteEntryAt.of_parts`). -/
theorem EvenRouteEntrance.entryInput_of_parts (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType)
    (P : E.EntryParts raw) : E.EntryInput raw :=
  haveI : Nonempty (Fin q) := E.nonempty
  letI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  RouteEntryAt.of_partsSt E.X Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw) P

end Entrance

/-- **The entry of the record of the text at every entrance of every even datum** (Section 14) from its parts there:
the entry premise of `routeOpenInputs_of_witnessEntry`. -/
theorem routeEntryInputs_of_parts
    (parts : ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, E.EntryParts raw) :
    ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
        ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, E.EntryInput raw :=
  fun C hev raw hroots E => E.entryInput_of_parts raw (parts C hev raw hroots E)

end SymPlGH.Record.Direct
