module

public import SymPlGH.Paper.Section14RecordAssemblyFinalConcrete
public import SymPlGH.Paper.Section14RecordAssemblyFinalTable
public import SymPlGH.Paper.Section14RecordAssemblyFinalPrinter
public import SymPlGH.Paper.Section14RecordPlusDatumProgramsMain
public import SymPlGH.Paper.Section14RecordPlusDatumProgramsKit
public import SymPlGH.Paper.Section14RecordPlusPrintedConcrete

/-!
# Lemmas 14.23, 14.34, 14.37 and the first half of 14.24 from the clauses at the matrix of the datum

At every even datum with a framed cyclic presentation of finite raw type and a conjugation with the roots of the copy
scales, every entrance of the route with a wire system gives the construction of Lemma 14.23 at the matrix of the
datum from its clauses (`Section14ConcreteParts.concrete`). So:
* `lemma14_17_of_parts` and `lemma14_24Exponents_of_parts` give Lemma 14.23 and the first half of Lemma 14.38 from
  the clauses at every even datum (`PartsEvery`);
* `lemma14_20And23_of_partsLedger` gives Lemmas 14.34 and 14.37 from the clauses and the entry of the table through a
  private expression at their pieces (`PartsLedgerEvery`);
* at the matrix of the datum the expansion of the outcomes is printed by a program, with the programs of the catalogue,
  of the kit and of the letters of the datum (`Section14Concrete.privateTableLedger_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record SymPlGH.Problem.CaiChen
open SymPlGH.UnitEquation

/-- **The clauses of the construction at the matrix of every even datum.** -/
def PartsEvery : Prop :=
  ∀ {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period : ℕ}
    (Cy : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
    Cy.HasFiniteRawType → D.ConjugationRoots → ∀ E : EvenRouteEntrance D Cy,
      letI := E.nonempty
      ∀ W : RouteWireSystem E.X, Section14ConcreteParts E.X Cy W

/-- **The clauses of the construction at the matrix of every even datum, with the entry of the table through a
private expression at their pieces.** -/
def PartsLedgerEvery : Prop :=
  ∀ {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period : ℕ}
    (Cy : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
    Cy.HasFiniteRawType → D.ConjugationRoots → ∀ E : EvenRouteEntrance D Cy,
      letI := E.nonempty
      ∀ W : RouteWireSystem E.X, ∃ H : Section14ConcreteParts E.X Cy W, H.concrete.pieces.PrivateTableLedger

/-- The construction at the matrix of every even datum from its clauses. -/
theorem concreteEvery_of_parts (h : PartsEvery) : ConcreteEvery := by
  intro q P₀ R₀ D period Cy hev hraw hroots E W
  let _ := E.nonempty
  exact ⟨(h Cy hev hraw hroots E W).concrete⟩

/-- **Lemma 14.23 from the clauses at the matrix of the datum.** -/
theorem lemma14_17_of_parts (h : PartsEvery) : Lemma14_17 :=
  lemma14_17_of_concrete (concreteEvery_of_parts h)

/-- **Lemma 14.38, first half, from the clauses at the matrix of the datum.** -/
theorem lemma14_24Exponents_of_parts (h : PartsEvery) : Lemma14_24Exponents :=
  lemma14_24Exponents_of_concrete (concreteEvery_of_parts h)

/-- **Lemmas 14.34 and 14.37 from the clauses at the matrix of the datum** and the entry of the table through a
private expression at their pieces. -/
theorem lemma14_20And23_of_partsLedger (h : PartsLedgerEvery) : Lemma14_20And23 := by
  refine lemma14_20And23_of_concreteLedger fun {q P₀ R₀ D period} Cy hev hraw hroots E W => ?_
  let _ := E.nonempty
  obtain ⟨H, hL⟩ := h Cy hev hraw hroots E W
  exact ⟨H.concrete, hL⟩

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype in
/-- **The entry ledger through a private expression at the matrix of the datum**, from a private expression of every
input with its expansion, a conversion of the tuples of labels with its alternatives and the entry of the private
expression on every covering ledger: the expansion of the outcomes is printed with the programs of the catalogue, of
the kit and of the letters of the datum. -/
theorem Section14Concrete.privateTableLedger_of (S : Section14Concrete X Cp)
    (hrest : ∃ (Xe : CompressedExpansion S.pieces.plusData.R.signature)
      (wsEval : Input D → WordProgram) (cEval : Input D → CExpr S.pieces.plusData.R.signature)
      (φL : Program (RecordEntryQuery (Input D) S.pieces.plusData.labels)
        (Option (List (Fin S.pieces.plusData.labels))) (recordEntryQueryBits (InputBits D))
        (optionBitEncoding (listBitEncoding (finBitEncoding S.pieces.plusData.labels)))),
      (∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ {E : OExpr S.pieces.plusData.R.signature [] []} {ps : List ℕ}
        (hE : CExpr.expandVars S.pieces.plusData.X (Record.plus S.pieces.plusData S.pieces.cat S.pieces.K r).1
          (Record.plus S.pieces.plusData S.pieces.cat S.pieces.K r).2 = some (⟨[], [], E⟩, ps)),
        PrivateAlternatives (wsOf := wsEval) (cOf := cEval) Xe (Record.plus S.pieces.plusData S.pieces.cat S.pieces.K r).1
          (Record.plus S.pieces.plusData S.pieces.cat S.pieces.K r).2 x φL hE) ∧
      ∃ (Fs : Set S.pieces.plusData.L.K), Fs.Finite ∧ (0 : S.pieces.plusData.L.K) ∉ Fs ∧
        ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
          (val : ScalarLedger Γ k →* S.pieces.plusData.L.Kˣ),
          (∀ c ∈ Fs, ∃ g, ((val g : S.pieces.plusData.L.Kˣ) : S.pieces.plusData.L.K) = c) →
            Nonempty (PlusEntryLedger (withEvalX S.pieces.plusData Xe) (InputBits D) wsEval cEval Γ k val)) :
    S.pieces.PrivateTableLedger :=
  S.pieces.privateTableLedger_of (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (datumLetterOfP X)
    (concreteLetterOfP_run X) S.tableValue
    (fun _ r _ _ => plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program) hrest

/-- **The facts of the table at the matrix of the datum** from the data of an entry on every ledger covering a finite
set of nonzero factors, at the program of the expansion of the outcomes with its decorated program
(`Section14Concrete.plusDecoProgramWith`). -/
theorem Section14Concrete.tableFacts_of_entryData (S : Section14Concrete X Cp)
    (Fs : Set S.pieces.plusData.L.K) (hFs : Fs.Finite) (h0 : (0 : S.pieces.plusData.L.K) ∉ Fs)
    (hdata : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
      (val : ScalarLedger Γ k →* S.pieces.plusData.L.Kˣ),
      (∀ c ∈ Fs, ∃ g, ((val g : S.pieces.plusData.L.Kˣ) : S.pieces.plusData.L.K) = c) →
        PlusEntryLedgerData S.pieces.plusData (InputBits D) S.pieces.plusWs
          (S.pieces.plusCOf S.plusDecoProgramWith) Γ k val) :
    TableFacts S.pieces :=
  S.tableFacts_of_data S.plusDecoProgramWith Fs hFs h0 hdata

end Route

end SymPlGH.Paper.Section14Record
