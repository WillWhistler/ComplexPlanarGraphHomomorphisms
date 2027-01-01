module

public import SymPlGH.Paper.Section14RecordWiringRunRows
public import SymPlGH.Paper.Section14RecordWiringRuns
public import SymPlGH.Paper.Section14RecordWiringSeriesContractionMove
public import SymPlGH.Paper.Section14RecordWiringShadedSeries
public import SymPlGH.Paper.Section14RecordWiringSeriesWBConcrete
public import SymPlGH.Paper.Section14RecordWiringShadedLeafConcrete
public import SymPlGH.Paper.Section14RecordWiringSeriesWLPMove
public import SymPlGH.Paper.Section14RecordAssemblyPartsEvery

/-!
# Lemma 14.39 (b) and (d) along the run of Lemma 14.23 (Section 14.10.1)

At the matrix of the datum each of the five moves is a row of steps of the wiring record (`MoveSpecSeries`): the
contraction (`concrete_m2Series`), the shaded bigon (`concrete_sbSeries`), the unshaded bigon (`concrete_ubSeries`),
the shaded doubled leaf (`concrete_slSeries`) and the unshaded doubled leaf (`concrete_wlpOp_moveSpecSeries`). So any
two consecutive records of the run of Lemma 14.23 are joined by a row of steps (`concrete_records_rows`): every
operation of the moves writes the program after the one before it, leaving its nodes as they are, and acts on the runs
in series, joining no two runs and copying no wire. With the clauses of `lemma14_39_concrete` this is Lemma 14.39 at
every even datum along the run of `lemma14_17` (`lemma14_39_rows_concrete`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} (Cp : FramedCyclicPresentation D period')

/-- **The five moves at the matrix of the datum are rows of steps of the wiring record** (Lemma 14.39 (b), (d)). -/
theorem concrete_moveSpecSeries (W : RouteWireSystem X) :
    ∀ kind, MoveSpecSeries (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) kind (concreteOp X W Cp.tagPeriod kind)
  | .contraction => concrete_m2Series W
  | .shadedBigon => concrete_sbSeries X Cp W
  | .unshadedBigon => concrete_ubSeries X Cp W
  | .shadedLeaf => concrete_slSeries X Cp W
  | .unshadedLeaf => concrete_wlpOp_moveSpecSeries X Cp.tagPeriod W

/-- **At the matrix of the datum, consecutive records of the run of Lemma 14.23 are joined by rows of steps of the
wiring record** (Lemma 14.39 (b), (d)). -/
theorem concrete_records_rows {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D) :
    List.IsChain (Record.RunRow (concreteCat X) (recordKit X Cp.tagPeriod)) (H.concrete.pieces.run x).records :=
  H.concrete.records_rows (concrete_moveSpecSeries X Cp W) x

end Route

/-- **Lemma 14.39 at every even datum, along the run of Lemma 14.23** (the run of `lemma14_17`, made by the clauses
`partsEvery` at every entrance of the route with a wire system): the clauses of `lemma14_39_concrete`, and (b), (d) as
the record of the operations: any two consecutive records of the run are joined by a row of steps, each of which writes
the program after the one before it, leaving its nodes as they are, and acts on the runs in series (a subdivision, a
removal, a regrouping or an addition), joining no two runs and copying no wire. -/
theorem lemma14_39_rows_concrete {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
    {D : FramedProductData P₀ R₀} {period : ℕ} (Cy : FramedCyclicPresentation D period)
    (hev : FramedCyclicPresentation.IsEvenDatum D period) (hraw : Cy.HasFiniteRawType) (hroots : D.ConjugationRoots)
    (E : EvenRouteEntrance D Cy) :
    letI := E.nonempty
    ∀ W : RouteWireSystem E.X,
      let S := (partsEvery Cy hev hraw hroots E W).concrete.pieces
      (∀ x, List.IsChain (Record.RunRow S.cat S.K) (S.run x).records) ∧
      (∀ x, ∀ r ∈ (S.run x).records,
        (∀ q < r.program.length, ∀ q' < r.program.length,
          (∃ c o, r.program.getD q .empty = .letter c o) → (∃ c o, r.program.getD q' .empty = .letter c o) →
          ¬ Record.SharedLeaf S.K r q → ¬ Record.SharedLeaf S.K r q' →
          ∀ p p' a b, Record.WOcc S.cat S.K r q p a → Record.WOcc S.cat S.K r q' p' b →
            Record.WLinked S.cat S.K r a b → q = q' ∧ p = p') ∧
        (Backward r.program ∧ (∀ p < r.program.length, r.program.word p ≠ []) ∧ r.ExprsLinear) ∧
        (r.ContentItems S.K ∧ ∀ f ∈ r.faces, (nodeValue S.K r f.2.2).tgt = (Record.faceReading f).flatMap r.itemWord) ∧
        Bounded (gsize D x) r) ∧
      (∀ r r', PlusRunInvW S.cat S.K r → Record.RunSeries S.cat S.K r r' → PlusRunInvW S.cat S.K r') ∧
      (∀ r rs, PlusRunInvW S.cat S.K r → List.IsChain (Record.RunLink S.cat S.K) (r :: rs) →
        PlusRunInvW S.cat S.K (rs.getLastD r)) := by
  letI := E.nonempty
  intro W
  exact ⟨concrete_records_rows E.X Cy (partsEvery Cy hev hraw hroots E W),
    lemma14_39_concrete Cy hev hraw hroots E W⟩

end SymPlGH.Paper.Section14Record
