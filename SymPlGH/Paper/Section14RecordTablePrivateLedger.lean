module

public import SymPlGH.Paper.Section14RecordTableLedger
public import SymPlGH.Paper.Section14RecordPlusEntryPrivateLedger

/-!
# The entry ledger of the pieces through a private expression (Lemma 14.37)

The ledger clause of the pieces of Lemma 14.23 through a private expression (`Section14Pieces.PrivateTableLedger`):
a program `exprPubP` printing the expansion `D⁺ = Record.plus` of the closed record of every outcome of the run, a
private expression (`wsEval`, `cEval`) of every input with its own expansion `Xe`, a conversion `φL` of the tuples of
labels of `D⁺` into tuples of labels of the private expression with its alternatives at every outcome
(`PrivateAlternatives`), and a finite set of nonzero factors such that on every ledger whose values contain them the
programs and facts of an entry of the private expression hold (`PlusEntryLedger` at `withEvalX`). It is the ledger
clause of `Lemma14_23PrivateLedgerWith` at the pieces.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.UnitEquation SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record SymPlGH.Core SymPlGH.Bridge SymPlGH.NativeOwner

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

namespace Section14Pieces

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **The entry ledger of the pieces through a private expression**: the ledger clause of
`Lemma14_23PrivateLedgerWith` at the kit, the run, the data and the catalogue of the pieces, for the expansion
`Record.plus`. -/
def PrivateTableLedger (S : Section14Pieces D) : Prop :=
  ∃ (exprPubP : Program (Input D) (CExpr S.plusData.R.signature) (InputBits D) compressBits)
    (Xe : CompressedExpansion S.plusData.R.signature)
    (wsEval : Input D → WordProgram) (cEval : Input D → CExpr S.plusData.R.signature)
    (φL : Program (RecordEntryQuery (Input D) S.plusData.labels) (Option (List (Fin S.plusData.labels)))
      (recordEntryQueryBits (InputBits D)) (optionBitEncoding (listBitEncoding (finBitEncoding S.plusData.labels)))),
    (∀ x r root, (S.run x).outcome = some (r, root) →
      exprPubP.run x = (Record.plus S.plusData S.cat S.K r).2) ∧
    (∀ x r root, (S.run x).outcome = some (r, root) → ∀ {E : OExpr S.plusData.R.signature [] []} {ps : List ℕ}
      (hE : CExpr.expandVars S.plusData.X (Record.plus S.plusData S.cat S.K r).1
        (Record.plus S.plusData S.cat S.K r).2 = some (⟨[], [], E⟩, ps)),
      PrivateAlternatives (wsOf := wsEval) (cOf := cEval) Xe (Record.plus S.plusData S.cat S.K r).1
        (Record.plus S.plusData S.cat S.K r).2 x φL hE) ∧
    ∃ (Fs : Set S.plusData.L.K), Fs.Finite ∧ (0 : S.plusData.L.K) ∉ Fs ∧
      ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
        (val : ScalarLedger Γ k →* S.plusData.L.Kˣ),
        (∀ c ∈ Fs, ∃ g, ((val g : S.plusData.L.Kˣ) : S.plusData.L.K) = c) →
          Nonempty (PlusEntryLedger (withEvalX S.plusData Xe) (InputBits D) wsEval cEval Γ k val)

end Section14Pieces

end SymPlGH.Paper.Section14Record
