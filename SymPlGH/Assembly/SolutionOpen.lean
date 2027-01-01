module

public import SymPlGH.Util.KernelRefl
public import SymPlGH.Assembly.RouteParts
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessDataEvery
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDataOf
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenRoute
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDataRoute
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryOpenRoute
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQGauge
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutKeySumsProof
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodesParts
public import SymPlGH.Evaluation.Odd.Record.Bent.BentFrameWiringParts
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCellDataEntry

/-!
# The dichotomy and its decidability from the data of the routes

Theorems A and 45.2, Sections 14, 15 and 17, Lemmas 14.36 and 14.37.

At the route of an entrance the premises of the data of the support witness come from their inputs
(`RouteWitnessOpenInAt`, `routeWitnessOpenRoute`) at environment tables, a code of the permutations and probe tables;
with the gate of the entry on every covering ledger at the tables of the entries of the route (`RouteEntryGateIn`,
`routeEntryTables`, giving the premises of the entry by `routeEntryOpenRoute`) they form the open data of the route
(`RouteOpenData`), which give the data of the support witness (`RouteOpenData.witnessData`) and of
the entry (`RouteOpenData.entryData`).

The eight results of `statements` follow from the inputs of `SolutionOpen`:

* the record tags with the inputs at the cut at every presentation of the normal form (`CutInputsEveryP`);
* the data of type Q at the cut (`Ribbon.CutQDataExists`), which give the records assembly on blocks of type Q
  (`Ribbon.cutAssemblyQExists_of`); the key sums of the balanced blocks of type M hold (`Ribbon.cutKeySumsExists`);
* the inputs of the support witness and the gate of the entry at every entrance of every even datum, at common
  environment tables and code (`RouteOpenEvery`), which give the parts of the support witness and of the entry;
* the parts of the codes of every cell (`CellCodesParts`), which give the codes of the verification component at every
  cell;
* the double crossing of the uncut host at every cell (`RNatHostLiftCore`), the inputs of the projection rule
  (`RNatBentRuleInputs`) and, at every record frame at the cell's own codes, the facts of the copies of the centre, the
  types of the selected pieces and the positions and carriers at every corner (`RNatBentFrameRest`), which give the
  data of the host (`RNatBentCellData`), so the parts of the complete entries and the programs of the cap tests at every
  record frame.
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
  (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
  (Ct : FramedCyclicPresentation D period) (rawt : Ct.HasFiniteRawType)

/-- Store the dependent fields with their common indices. The environment and code index
both the witness and the gate. -/
structure RouteOpenFields (Env : Type 1) (Perm : Type) (U : (Λ : Type) → [CommGroup Λ] → Type)
    (Tabs : (Λ : Type) → [CommGroup Λ] → U Λ → Type)
    (Wit : Env → {n : ℕ} → (Perm ↪ Fin n) → {Λ : Type} → [CommGroup Λ] → {val : U Λ} → Tabs Λ val → Type 1)
    (Gate : Env → {n : ℕ} → (Perm ↪ Fin n) → Type 1) : Type 1 where
  ET : Env
  {d₀' : ℕ}
  code₀' : Perm ↪ Fin d₀'
  {Λ : Type}
  [commGroup : CommGroup Λ]
  {val : U Λ}
  Pt : Tabs Λ val
  witness : Wit ET code₀' Pt
  G : Gate ET code₀'

attribute [instance] RouteOpenFields.commGroup

set_option maxHeartbeats 1750000 in
/-- **The open data of the route** (Section 14; Lemmas 14.36 and 14.37): environment tables of the walks, a
code of the permutations of the datum of the route and probe tables, with the inputs of the premises of the data of
the support witness there; at the tables of the entries of the route (`routeEntryTables`), the gate of the entry on
every covering ledger (`RouteEntryGateIn`), at the same environment tables and code. -/
abbrev RouteOpenData : Type 1 :=
  RouteOpenFields (RouteEnvTables X)
    ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Perms
    (fun Λ _ => Λ →* (routeLetters X).K.Kˣ)
    (fun Λ _ val => ProbeTables (routeML X) (routeML_size_pos X) Λ val)
    (fun ET _ code _ _ _ Pt => RouteWitnessOpenInAt X d Cp finite ET code Pt)
    (fun ET _ code => ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
      (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
      (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
        ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c),
      RouteEntryGateIn X d Cp finite Ct rawt ET code Γ k val hval)

variable {X d Cp finite Ct rawt}

/-- **The premises of the data of the support witness at the route from its open data**
(`routeWitnessOpenRoute`). -/
def RouteOpenData.witnessOpen (O : RouteOpenData X d Cp finite Ct rawt) :
    RouteWitnessOpenAt X d Cp finite O.ET O.code₀' :=
  routeWitnessOpenRoute X d Cp finite O.ET O.code₀' O.Pt O.witness

/-- **The data of the support witness at the route from its open data** (Lemma 14.36, `routeWitnessDataOf`). -/
def RouteOpenData.witnessData (O : RouteOpenData X d Cp finite Ct rawt) :
    RouteWitnessData X (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1)
      (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) :=
  routeWitnessDataOf X d Cp finite O.ET O.code₀' O.witnessOpen

/-- **The data of the entry of the record of the text at the route from its open data** (Lemma 14.37 and Section 14,
`routeEntryDataOf`). -/
def RouteOpenData.entryData (O : RouteOpenData X d Cp finite Ct rawt) :
    RouteEntryData X (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1) :=
  routeEntryDataOf X d Cp finite O.ET O.code₀' O.witnessOpen (routeEntryTables X d Cp finite Ct rawt)
    (routeEntryOpenRoute X d Cp finite Ct rawt O.ET O.code₀' O.G)

end Route

section Entrance

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {n : ℕ}
  {Cy : FramedCyclicPresentation D n}

/-- **The open data of the route at the entrance of an even datum** (Section 14): `RouteOpenData` at the route
of the entrance, the cyclic presentation read at its tag period. -/
def EvenRouteEntrance.OpenData (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType) : Type 1 :=
  haveI : Nonempty (Fin q) := E.nonempty
  letI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  RouteOpenData E.X 0 Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod raw) Cy.atTagPeriod
    (Cy.hasFiniteRawType_atTagPeriod raw)

set_option maxHeartbeats 4000000 in
/-- **The data of a support witness at the entrance from the open data of the route.** -/
theorem EvenRouteEntrance.witnessData_of_open (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType)
    (O : E.OpenData raw) : Nonempty (E.WitnessData raw) := by
  haveI : Nonempty (Fin q) := E.nonempty
  letI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  kernel_exact Nonempty.intro (RouteOpenData.witnessData (X := E.X) (d := 0) (Cp := Cy.atTagPeriod)
    (finite := Cy.hasFiniteRawType_atTagPeriod raw) (Ct := Cy.atTagPeriod)
    (rawt := Cy.hasFiniteRawType_atTagPeriod raw) (by kernel_exact O))

set_option maxHeartbeats 4000000 in
/-- **The data of the entry of the record of the text at the entrance from the open data of the route.** -/
theorem EvenRouteEntrance.entryData_of_open (E : EvenRouteEntrance D Cy) (raw : Cy.HasFiniteRawType)
    (O : E.OpenData raw) : Nonempty (E.EntryData raw) := by
  haveI : Nonempty (Fin q) := E.nonempty
  letI : DecidableEq (routeLetters E.X).K.K := Classical.decEq _
  kernel_exact Nonempty.intro (RouteOpenData.entryData (X := E.X) (d := 0) (Cp := Cy.atTagPeriod)
    (finite := Cy.hasFiniteRawType_atTagPeriod raw) (Ct := Cy.atTagPeriod)
    (rawt := Cy.hasFiniteRawType_atTagPeriod raw) (by kernel_exact O))

end Entrance

end SymPlGH.Record.Direct

namespace SymPlGH.Assembly.OuterJoin

open SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Record.Direct
open SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Odd.Record (CellCodesParts RNatHostLiftCore RNatBentRuleInputs RNatBentFrameRest
  rnatBentCellData_of_rest)

/-- **The open data of the route at every entrance of every even datum** (Section 14). -/
def RouteOpenEvery : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
      ∀ raw : C.HasFiniteRawType, D.ConjugationRoots → ∀ E : EvenRouteEntrance D C, Nonempty (E.OpenData raw)

/-- **The support witness programs at every entrance from the open data of the route**
(`routeWitnessParts_every_of_data`). -/
theorem routeWitnessEvery_of_open (h : RouteOpenEvery) : RouteWitnessEvery :=
  routeWitnessEvery_of_parts (routeWitnessParts_every_of_data fun C hev raw hroots E =>
    (h C hev raw hroots E).elim (E.witnessData_of_open raw))

/-- **The entry of the record of the text at every entrance from the open data of the route**
(`routeEntryParts_every_of_data`). -/
theorem routeEntryEvery_of_open (h : RouteOpenEvery) : RouteEntryEvery :=
  routeEntryEvery_of_parts (routeEntryParts_every_of_data fun C hev raw hroots E =>
    (h C hev raw hroots E).elim (E.entryData_of_open raw))

/-- **The data of the routes of the dichotomy** (Sections 15 and 17; Lemmas 14.36 and 14.37): the inputs at
the cut, the data of type Q at the cut, the open data of the route at every entrance of every even datum, the parts of
the codes of every cell and the data of the host of the cell at the cell's own codes. -/
structure SolutionOpen where
  /-- The record tags with the inputs at the cut at every presentation of the normal form Lemma 17.27. -/
  cut : CutInputsEveryP
  /-- The data of type Q at the cut (Section 17). -/
  cutQ : Ribbon.CutQDataExists
  /-- The inputs of the support witness and the premises of the entry at every entrance of every even datum
  (Section 14). -/
  route : RouteOpenEvery
  /-- The parts of the codes of every cell (Section 15). -/
  codes : CellCodesParts
  /-- The double crossing of the uncut host with its slot conjugates at every cell (Lemma 15.17). -/
  hostCore : RNatHostLiftCore
  /-- The inputs of the projection rule at the cell's own codes at every record frame (Section 15). -/
  rule : RNatBentRuleInputs
  /-- The facts of the frame parts of the data of the host of the cell at every record frame (Section 15). -/
  bent : RNatBentFrameRest

/-- **The dichotomy and the decidability statement from the data of the routes** (Theorems A and 45.2). -/
theorem SolutionOpen.statements (H : SolutionOpen) :
    DichotomyStatement ∧ SymPlGH.Decision.DecidabilityStatement :=
  OuterJoin.statements H.cut (Ribbon.cutAssemblyQExists_of H.cutQ) Ribbon.cutKeySumsExists
    (routeWitnessEvery_of_open H.route) (routeEntryEvery_of_open H.route) H.codes.rnatCodesAtCells
    (SymPlGH.Evaluation.Odd.Record.rnatEntry_of_cellData (rnatBentCellData_of_rest H.hostCore H.rule H.bent))
    (SymPlGH.Evaluation.Odd.Record.rnatCapTests_of_cellData (rnatBentCellData_of_rest H.hostCore H.rule H.bent))

/-- **The dichotomy from the data of the routes** (Theorem A). -/
theorem SolutionOpen.dichotomy (H : SolutionOpen) : DichotomyStatement :=
  H.statements.1

/-- **The decidability statement from the data of the routes** (Theorems A and 45.2). -/
theorem SolutionOpen.decidability (H : SolutionOpen) : SymPlGH.Decision.DecidabilityStatement :=
  H.statements.2

end SymPlGH.Assembly.OuterJoin
