module

public import SymPlGH.Evaluation.Odd.Record.BlockIndexDensities
public import SymPlGH.Evaluation.Odd.Record.ParityPairProgram
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional

/-!
# The block indices printed by a program

Theorem 15.20 and Lemma 15.24.

The block indices of the vertices of the tree state and of the caps of the cap system of a shaped input
(`inputIdx`, `inputCapIdx`), as naturals in order (`idxNat`), are printed by one program from the token word and the
codes of the labels (`IdxPrinted`), in the form of `GapsPrinted`. The indices of the marginals are printed when the
rows of the test codes are (`MargRowsPrinted`, `idxPrinted_of_margRows`): a fixed program reads the index from each
row (`rowIdxProgram`), the first code `2`, otherwise the first code `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open Bend RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- The block indices of the vertices and then of the caps of a shaped input, as naturals. -/
def idxNat (Jx Jcx : ShapedInput R → ℕ → Fin V.blockCount) (x : ShapedInput R) : List ℕ :=
  (List.range (treeVertices R.slotAct x.tree x.treeLabels).length).map (fun k => (Jx x k).val) ++
    (List.range (capVerticesTw x.caps x.capLabels (List.range x.word.length)
      (List.replicate x.word.length 1)).length).map fun k => (Jcx x k).val

/-- **The block indices are printed by a program** (Lemma 15.24): for every coding of the labels, one program
reads, from the token word and the codes of the labels of every shaped input, the block indices of its vertices and
then of its caps, in their order. -/
def IdxPrinted (Jx Jcx : ShapedInput R → ℕ → Fin V.blockCount) : Prop :=
  ∀ {d : ℕ} (code : R.Perms ↪ Fin d),
    ∃ program : Program (List ExprToken × List (Fin d)) (List ℕ)
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) (listBitEncoding natBitEncoding),
      (∀ a, R.readerCount a ≤ d) → ∀ (x : ShapedInput R) (z : Fin (Expr.arity x.expr) → Fin d),
        Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
          program.run (x.expr.tokens, List.ofFn z) = V.idxNat Jx Jcx x

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

/-- **The index read from a row of test codes, as a program**: the first code `2`, otherwise the first code `1`,
otherwise `b₀`. -/
def rowIdxProgram (b₀ : ℕ) : Program (List ℕ) ℕ (listBitEncoding natBitEncoding) natBitEncoding :=
  let NL := listBitEncoding natBitEncoding
  let len : Program (List ℕ) ℕ NL natBitEncoding := lengthFramedList natBitEncoding
  let first (c : ℕ) : Program (List ℕ) ℕ NL natBitEncoding :=
    (firstIndexFramedList natBitEncoding).comp ((constant NL natBitEncoding c).fanout (Program.identity NL))
  let found (c : ℕ) : Program (List ℕ) Bool NL boolBitEncoding := lessThan.comp ((first c).fanout len)
  let inner : Program (List ℕ) ℕ NL natBitEncoding :=
    (selectByBool natBitEncoding).comp ((found 1).fanout ((first 1).fanout (constant NL natBitEncoding b₀)))
  (selectByBool natBitEncoding).comp ((found 2).fanout ((first 2).fanout inner))

/-- The row index program returns the first position of a `2`, else of a `1`, else the default. -/
theorem rowIdxProgram_run (b₀ : ℕ) (row : List ℕ) :
    (rowIdxProgram b₀).run row = if row.idxOf 2 < row.length then row.idxOf 2 else
      if row.idxOf 1 < row.length then row.idxOf 1 else b₀ := by
  simp [rowIdxProgram]

/-- The row index program on the codes of all blocks computes the row index. -/
theorem rowIdxProgram_finRange {N : ℕ} (b₀ : Fin N) (code : Fin N → ℕ) :
    (rowIdxProgram b₀.val).run ((List.finRange N).map code) =
      (VerificationData.rowIdx b₀ ((List.finRange N).map code)).val := by
  rw [rowIdxProgram_run, List.length_map, List.length_finRange]
  unfold VerificationData.rowIdx
  split_ifs <;> rfl

namespace VerificationData
open VerShared (idxNat)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
