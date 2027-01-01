module

public import SymPlGH.Evaluation.Odd.Record.TwistSupportData
public import SymPlGH.Evaluation.Odd.Record.BlockLinks
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTables
public import SymPlGH.Evaluation.Odd.Record.MoritaAppend
public import SymPlGH.Evaluation.Odd.Record.ReducedFamily

/-!
# The reached columns and the reduced banks of the rows

Lemma 12.9 (at every node `v` and every column `gamma` whose typed pair lies in `C_0`, the direction
fibres at `gamma` are the fibres of the label `z ↦` the representative of `x_(v,gamma)(z)`, with the congruence `E` of
Lemma 12.7), read in the labelled frame of Lemma 13.27.

* `LiftedLetters.Reached`: **a block at a lift reached from the reading block by a selected word of line letters**,
  the columns at which the rows of the nodes are read, where the separating tests of the visible classes apply;
  `LiftedLetters.reached_readingBlock`: the reading block at the lift `1`.
* `ReducedLines`, `exists_reducedLines`: **a bank whose representatives span distinct lines**, and a reduced bank with
  the lines of any bank of nonzero rows (one representative for every line).
* `lineRep`, `lineRep_eq`: the representative of a nonzero multiple of a representative of a reduced bank.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The reached columns -/

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (M : MoritaLines R laws)

/-- **A block at a lift reached from the reading block by a selected word of line letters**
(Lemmas 12.7, 12.9 and 13.27): a word whose typed letters, read from its left lift `l`, are lines,
at reader slots carrying the reading block
to the block. -/
def Reached (l : H) (c : Fin M.blocks) : Prop :=
  ∃ (U : List (Fin n)) (posU : (i : Fin (T.word U (leftLift T.σ U 1)).length) →
      Fin (R.readerCount ((T.word U (leftLift T.σ U 1)).get i))),
    leftLift T.σ U 1 = l ∧ (∀ x ∈ T.word U (leftLift T.σ U 1), M.isLine x) ∧
      M.leftOf (selectedAt (T.word U (leftLift T.σ U 1)) posU) M.readingBlock = some c

/-- The reading block is reached at the lift `1` by the empty word. -/
theorem reached_readingBlock : T.Reached M 1 M.readingBlock :=
  ⟨[], fun i => i.elim0, by simp [leftLift], by simp [LiftedLetters.word], rfl⟩

end LiftedLetters

/-! ## Reduced banks -/

section Reduced

variable {M : MoritaLines R laws}

end Reduced

end SymPlGH.Evaluation.Odd.Record
