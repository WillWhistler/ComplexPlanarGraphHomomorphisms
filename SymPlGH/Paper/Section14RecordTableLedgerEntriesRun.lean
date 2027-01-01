module

public import SymPlGH.Paper.Section14RecordTableLedger
public import SymPlGH.Paper.Section14RecordTableLedgerEntries

/-!
# The entry ledger of the table at the outcomes of the run (Lemma 14.37)

The ledger clause of the facts of the table (`TableFacts.ledger`) asks for programs `wsOf`, `cOf` agreeing with the
expansion `D⁺` at the outcomes of the run, and a finite set of nonzero factors with the programs and facts of an entry
on every ledger covering it. The expression `cOf` is read by the program of the expansion with its decorated program
(`Section14Pieces.exists_exprDecoP`); the word program `wsOf` is that of the expansion at the outcome
(`Section14Pieces.plusWs`). The data of an entry on every covering ledger gives the clause
(`Section14Pieces.tableLedger_of_data`, through `PlusEntryLedger.ofData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.UnitEquation SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record SymPlGH.Core SymPlGH.Bridge SymPlGH.NativeOwner

namespace Section14Pieces

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (S : Section14Pieces D)

/-- **The word program of the expansion at the outcome of the run** of an input (the empty program off the
outcomes). -/
def plusWs (x : Input D) : WordProgram :=
  match (S.run x).outcome with
  | some (r, _) => (Record.plus S.plusData S.cat S.K r).1
  | none => []

theorem plusWs_outcome {x : Input D} {r : Record} {root : ℕ} (h : (S.run x).outcome = some (r, root)) :
    S.plusWs x = (Record.plus S.plusData S.cat S.K r).1 := by
  simp only [plusWs, h]

/-- **The expression of the expansion read by its program**, from a program of the expansion of the outcomes. -/
def plusCOf (hplus : PlusDecoProgramWith D S.plusData Record.plus S.cat S.K S.run recordData) (x : Input D) :
    CExpr S.plusData.R.signature :=
  ((S.exists_exprDecoP hplus).choose.run x).1

theorem plusCOf_outcome (hplus : PlusDecoProgramWith D S.plusData Record.plus S.cat S.K S.run recordData)
    {x : Input D} {r : Record} {root : ℕ} (h : (S.run x).outcome = some (r, root)) :
    S.plusCOf hplus x = (Record.plus S.plusData S.cat S.K r).2 :=
  (S.exists_exprDecoP hplus).choose_spec x r root h

/-- **The expression of the expansion is read by a program with its decorated program.** -/
def plusExprDecoP (hplus : PlusDecoProgramWith D S.plusData Record.plus S.cat S.K S.run recordData) :
    Program (Input D) (CExpr S.plusData.R.signature × DecoProgram) (InputBits D)
      (prodBitEncoding compressBits decoProgramBits) :=
  (S.exists_exprDecoP hplus).choose

theorem plusExprDecoP_run (hplus : PlusDecoProgramWith D S.plusData Record.plus S.cat S.K S.run recordData)
    (x : Input D) : ((S.plusExprDecoP hplus).run x).1 = S.plusCOf hplus x := rfl

/-- **The ledger clause of the facts of the table from the data of an entry** on every ledger covering a finite set
of nonzero factors, at the word programs and the expressions of the expansion at the outcomes. -/
theorem tableLedger_of_data (hplus : PlusDecoProgramWith D S.plusData Record.plus S.cat S.K S.run recordData)
    (Fs : Set S.plusData.L.K) (hFs : Fs.Finite) (h0 : (0 : S.plusData.L.K) ∉ Fs)
    (hdata : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
      (val : ScalarLedger Γ k →* S.plusData.L.Kˣ),
      (∀ c ∈ Fs, ∃ g, ((val g : S.plusData.L.Kˣ) : S.plusData.L.K) = c) →
        PlusEntryLedgerData S.plusData (InputBits D) S.plusWs (S.plusCOf hplus) Γ k val) :
    ∃ (wsOf : Input D → WordProgram) (cOf : Input D → CExpr S.plusData.R.signature),
      (∀ x r root, (S.run x).outcome = some (r, root) →
        wsOf x = (Record.plus S.plusData S.cat S.K r).1 ∧ cOf x = (Record.plus S.plusData S.cat S.K r).2) ∧
      ∃ (Fs : Set S.plusData.L.K), Fs.Finite ∧ (0 : S.plusData.L.K) ∉ Fs ∧
        ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
          (val : ScalarLedger Γ k →* S.plusData.L.Kˣ),
          (∀ c ∈ Fs, ∃ g, ((val g : S.plusData.L.Kˣ) : S.plusData.L.K) = c) →
            Nonempty (PlusEntryLedger S.plusData (InputBits D) wsOf cOf Γ k val) :=
  ⟨S.plusWs, S.plusCOf hplus, fun _ _ _ h => ⟨S.plusWs_outcome h, S.plusCOf_outcome hplus h⟩, Fs, hFs, h0,
    fun Γ _ _ k val hc => ⟨PlusEntryLedger.ofData (hdata Γ k val hc)⟩⟩

end Section14Pieces

end SymPlGH.Paper.Section14Record
