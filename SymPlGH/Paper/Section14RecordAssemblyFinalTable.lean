module

public import SymPlGH.Paper.Section14RecordAssemblyConcrete
public import SymPlGH.Paper.Section14RecordTableLedgerSpellsKit
public import SymPlGH.Paper.Section14RecordTableLedgerKit
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesRun
public import SymPlGH.Paper.Section14RecordKitDetachedReadsMain
public import SymPlGH.Paper.Section14RecordTablePrivateLedger

/-!
# The facts of the table at the matrix of the datum (Lemmas 14.34 and 14.37)

At the matrix of the datum the pieces of Lemma 14.23 (`Section14Concrete.pieces`) have the facts of the table
(`TableFacts`) once the entry ledger clause holds:
* the laws of the kit at the expansion and the facts of the catalogue on every program hold, from the reading of the
  maps `φ_ψ` of Lemma 14.22 as the expansion (`detachedReads`, `kit_tableValueHyps`);
* every program is spelled in old letters (`plusCatalogue_oldWords`);
* every letter of the kit is spelled in at most `W` letters of the datum (`plusCatalogue_wl_bound`);
* the decoders cover the labels and there is a label (`decodersCover_kit`, `labels_pos_kit`).

The ledger clause is given by a program of the expansion of the outcomes with its decorated program and the data of
an entry on every ledger covering a finite set of nonzero factors (`Section14Pieces.tableLedger_of_data`):
`Section14Concrete.tableFacts_of_data`.

The entry may also be computed through a private expression of every input (`Lemma14_23PrivateLedgerWith`):
`PrivateTableFacts` keeps the first five facts of the table and asks for the entry through a private expression
(`Section14Pieces.PrivateTableLedger`); `lemma14_20And23_of_privateTableFacts` gives Lemmas 14.34 and 14.37 from it, and
`lemma14_20And23_of_concreteLedger` at the matrix of every even datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.UnitEquation
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute


section Private

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **What the table and its entry through a private expression ask of the pieces of Lemma 14.23**: the first five
facts of the table (`TableFacts`) and the entry through a private expression (`Section14Pieces.PrivateTableLedger`). -/
structure PrivateTableFacts (S : Section14Pieces D) : Prop where
  value : ∃ (dimE : ℕ → ℕ) (wk : ℕ → Word), KitAtLaws S.cat dimE S.K wk S.scalars ∧
    ∀ x r root, (S.run x).outcome = some (r, root) → PieceHyps S.cat r.program dimE ∧
      ∀ e ∈ r.exprs, ∀ t w, e = .detached t w → t.SpellsV S.cat r.program (S.cat.side (S.K.wire w))
  oldWords : ∀ x r root, (S.run x).outcome = some (r, root) → S.cat.OldWords r.program
  wlBound : ∃ W, 1 ≤ W ∧ ∀ a, (S.cat.wl a).length ≤ W
  decoders : S.plusData.DecodersCover
  labels_pos : 0 < S.plusData.labels
  ledger : S.PrivateTableLedger

end Private

/-- **Lemmas 14.34 and 14.37** from the pieces of Lemma 14.23 with the first five facts of the table and the entry
through a private expression. -/
theorem lemma14_20And23_of_privateTableFacts
    (pieces : ∀ {n : ℕ} {P : Presentation n n} {R : ResiduePalette P}
      {D : FramedProductData P R} {period : ℕ} (C : FramedCyclicPresentation D period),
      FramedCyclicPresentation.IsEvenDatum D period → C.HasFiniteRawType →
      D.ConjugationRoots → ∃ S : Section14Pieces D, PrivateTableFacts S) :
    Lemma14_20And23 := by
  apply lemma14_20And23With_of_privateLedger Record.plus
  intro n P R D period C even raw roots
  obtain ⟨S, hT⟩ := pieces C even raw roots
  obtain ⟨-, h2, h3, -⟩ := S.run_spec
  obtain ⟨W, hW1, hW⟩ := hT.wlBound
  refine ⟨S.K, S.scalars, S.run, S.plusData, S.cat,
    2880 * (S.plusData.arity + S.plusData.numbers + 1) + 51200 * W * (S.K.arity + 20),
    5, h2, fun x r root h => ?_,
    fun x r root h => S.table_clause hT.value hT.oldWords hW1 hW hT.decoders h,
    hT.labels_pos, hT.ledger⟩
  obtain ⟨-, hcl, -, hv, -⟩ := h3 x r root h
  exact ⟨hcl, hv⟩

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

/-- **The value clause of the facts of the table at the matrix of the datum.** -/
theorem Section14Concrete.tableValue (S : Section14Concrete X Cp) :
    ∃ (dimE : ℕ → ℕ) (wk : ℕ → Word), KitAtLaws S.pieces.cat dimE S.pieces.K wk S.pieces.scalars ∧
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) → PieceHyps S.pieces.cat r.program dimE ∧
        ∀ e ∈ r.exprs, ∀ t w, e = .detached t w →
          t.SpellsV S.pieces.cat r.program (S.pieces.cat.side (S.pieces.K.wire w)) :=
  let h := kit_tableValueHyps X (detachedReads X) Cp.tagPeriod S.pieces.scalars
  S.pieces.tableValue_of_laws h.1 h.2.1

/-- **The facts of the table at the matrix of the datum**, from the ledger clause. -/
theorem Section14Concrete.tableFacts_of_ledger (S : Section14Concrete X Cp)
    (hledger : ∃ (wsOf : Input D → WordProgram) (cOf : Input D → CExpr S.pieces.plusData.R.signature),
      (∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        wsOf x = (Record.plus S.pieces.plusData S.pieces.cat S.pieces.K r).1 ∧
          cOf x = (Record.plus S.pieces.plusData S.pieces.cat S.pieces.K r).2) ∧
      ∃ (Fs : Set S.pieces.plusData.L.K), Fs.Finite ∧ (0 : S.pieces.plusData.L.K) ∉ Fs ∧
        ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
          (val : ScalarLedger Γ k →* S.pieces.plusData.L.Kˣ),
          (∀ c ∈ Fs, ∃ g, ((val g : S.pieces.plusData.L.Kˣ) : S.pieces.plusData.L.K) = c) →
            Nonempty (PlusEntryLedger S.pieces.plusData (InputBits D) wsOf cOf Γ k val)) :
    TableFacts S.pieces where
  value := S.tableValue
  oldWords _ r _ _ := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program
  wlBound := plusCatalogue_wl_bound X
  decoders := decodersCover_kit X (routeBlocks X) (routeBanks X)
  labels_pos := labels_pos_kit X (routeBlocks X) (routeBanks X)
  ledger := hledger

/-- **The facts of the table at the matrix of the datum**, from a program of the expansion of the outcomes with its
decorated program and the data of an entry on every ledger covering a finite set of nonzero factors. -/
theorem Section14Concrete.tableFacts_of_data (S : Section14Concrete X Cp)
    (hplus : PlusDecoProgramWith D S.pieces.plusData Record.plus S.pieces.cat S.pieces.K S.pieces.run recordData)
    (Fs : Set S.pieces.plusData.L.K) (hFs : Fs.Finite) (h0 : (0 : S.pieces.plusData.L.K) ∉ Fs)
    (hdata : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
      (val : ScalarLedger Γ k →* S.pieces.plusData.L.Kˣ),
      (∀ c ∈ Fs, ∃ g, ((val g : S.pieces.plusData.L.Kˣ) : S.pieces.plusData.L.K) = c) →
        PlusEntryLedgerData S.pieces.plusData (InputBits D) S.pieces.plusWs (S.pieces.plusCOf hplus) Γ k val) :
    TableFacts S.pieces :=
  S.tableFacts_of_ledger (S.pieces.tableLedger_of_data hplus Fs hFs h0 hdata)

/-- **The first five facts of the table and the entry through a private expression at the matrix of the datum**,
from the entry through a private expression. -/
theorem Section14Concrete.privateTableFacts (S : Section14Concrete X Cp) (hledger : S.pieces.PrivateTableLedger) :
    PrivateTableFacts S.pieces where
  value := S.tableValue
  oldWords _ r _ _ := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program
  wlBound := plusCatalogue_wl_bound X
  decoders := decodersCover_kit X (routeBlocks X) (routeBanks X)
  labels_pos := labels_pos_kit X (routeBlocks X) (routeBanks X)
  ledger := hledger

end Route

/-- **The construction at the matrix of every even datum with the entry through a private expression**: as
`ConcreteEvery`, with the entry of the table through a private expression at its pieces. -/
def ConcreteLedgerEvery : Prop :=
  ∀ {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period : ℕ}
    (Cy : FramedCyclicPresentation D period), FramedCyclicPresentation.IsEvenDatum D period →
    Cy.HasFiniteRawType → D.ConjugationRoots → ∀ E : EvenRouteEntrance D Cy,
      letI := E.nonempty
      RouteWireSystem E.X → ∃ S : Section14Concrete E.X Cy, S.pieces.PrivateTableLedger

/-- **Lemmas 14.34 and 14.37 from the construction at the matrix of the datum** with the entry through a private
expression. -/
theorem lemma14_20And23_of_concreteLedger (h : ConcreteLedgerEvery) : Lemma14_20And23 := by
  refine lemma14_20And23_of_privateTableFacts fun {n P R D period} C hev hraw hroots => ?_
  obtain ⟨E, ⟨W⟩⟩ := exists_routeWireSystem C hev hraw hroots
  let _ := E.nonempty
  obtain ⟨S, hS⟩ := h C hev hraw hroots E W
  exact ⟨S.pieces, S.privateTableFacts hS⟩

end SymPlGH.Paper.Section14Record
