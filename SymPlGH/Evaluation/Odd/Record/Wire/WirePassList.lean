module

public import SymPlGH.Evaluation.Odd.Record.Wire.WirePassCompress
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireRealize
public import SymPlGH.Evaluation.Odd.Codes.PassReindex
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellTwoSlot

/-!
# The passage of a larger base through the record word of a list of letters of the cell (Lemma 13.19)

Lemmas 13.19 and 15.16 (the letters `W`, `Wᵛ` are the carriers `W_1`, `W_{N-1}`).

The passage of a larger base through a letter of the cell at the datum with the wire is its passage through the charged
letter of charge `±1` of the letter, on the coordinates of the letter (`adjoinWireLetterPassOf_cellWire`). So its
passage through the record word of a list of letters of the cell is its passage through the word of their charged
letters (`listCable`), on the coordinates of the record word (`adjoinWireWordPassOf_cellWire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word PhysicalFrame SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace ResolvedChargedData

open SymPlGH.Even.Record

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) {Ω : Type} [Fintype Ω] [DecidableEq Ω]
  (Q : Fin (Charged.dLetters period) → Matrix (Fin qP × Ω) (Ω × Fin qP) ℂ)

/-- The passage through a word of one letter followed by the literal exchange is the passage through the letter. -/
theorem successive_exchange_apply (A : Matrix (Fin qP × Ω) (Ω × Fin qP) ℂ) (y : Fin qP) (a a' : Ω) (y' : Fin qP) :
    successiveCarrierPassage A (coordinateCodeExchange (D := Ω) (X := Unit)) ((y, ()), a) (a', (y', ())) =
      A (y, a) (a', y') := by
  rw [successiveCarrierPassage_apply, Finset.sum_eq_single a]
  · simp [coordinateCodeExchange, Matrix.one_apply]
  · intro h _ hh
    simp [coordinateCodeExchange, Ne.symm hh]
  · simp

/-- **The passage of a larger base through a letter of the cell** is its passage through the charged letter of the
letter, on the coordinates of the letter. -/
theorem adjoinWireLetterPassOf_cellWire (b : Bool) :
    X.adjoinWireLetterPassOf R E false Q (X.cellWireLetter R E b) =
      reindexCarrierPassage (X.cellWireCoord R E b) (Q (wireDLetter period b)) := by
  cases b
  · ext ⟨y, a⟩ ⟨a', y'⟩
    show successiveCarrierPassage (Q (Charged.dletter period false (ExpansionTable.pairDegV period false)))
        (coordinateCodeExchange (D := Ω) (X := Unit)) ((X.adjoinWireCoord E false 0) y, a)
        (a', (X.adjoinWireCoord E false 0) y') = _
    exact successive_exchange_apply (Q _) ((X.cellWireCoord R E false) y) a a' ((X.cellWireCoord R E false) y')
  · ext ⟨y, a⟩ ⟨a', y'⟩
    show successiveCarrierPassage
        (Q (X.base.dual (Charged.dletter period false (ExpansionTable.pairDegV period false))))
        (coordinateCodeExchange (D := Ω) (X := Unit)) ((X.adjoinWireCoord E false 1) y, a)
        (a', (X.adjoinWireCoord E false 1) y') = _
    have hQ : Q (X.base.dual (Charged.dletter period false (ExpansionTable.pairDegV period false))) =
        Q (wireDLetter period true) :=
      congrArg Q ((X.dual_wireLetter false).trans (congrArg (Charged.dletter period false) Degree.neg_one_eq))
    exact (successive_exchange_apply (Q _) ((X.cellWireCoord R E true) y) a a'
      ((X.cellWireCoord R E true) y')).trans (congrFun (congrFun hQ _) _)

/-- The coordinates of the record word of a list of letters of the cell as those of the word of their charged
letters. -/
def cellWireListEquiv : ∀ l : List Bool,
    WordIdx (X.adjoinWireDatum E false).letterDim (l.map (X.cellWireLetter R E)) ≃
      WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (wireKept period l)
  | [] => Equiv.refl _
  | b :: l => (X.cellWireCoord R E b).prodCongr (cellWireListEquiv l)

/-- **The passage of a larger base through the record word of a list of letters of the cell** is its passage through
the word of their charged letters, on the coordinates of the record word. -/
theorem adjoinWireWordPassOf_cellWire : ∀ l : List Bool,
    X.adjoinWireWordPassOf R E false Q (l.map (X.cellWireLetter R E)) =
      reindexCarrierPassage (X.cellWireListEquiv R E l) (listCable Q (wireKept period l))
  | [] => by
    ext ⟨⟨⟩, a⟩ ⟨a', ⟨⟩⟩
    rfl
  | b :: l => by
    show successiveCarrierPassage (X.adjoinWireLetterPassOf R E false Q (X.cellWireLetter R E b))
      (X.adjoinWireWordPassOf R E false Q (l.map (X.cellWireLetter R E))) = _
    rw [adjoinWireLetterPassOf_cellWire, adjoinWireWordPassOf_cellWire l, successiveCarrierPassage_reindexCarriers]
    rfl

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
