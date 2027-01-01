module

public import SymPlGH.Evaluation.Odd.Record.BendTrace
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimHom

/-!
# An opened map beside the identity of a word, read at the unit (Lemma 13.25)

Lemma 13.25 (opened maps; the tensor product of opened maps).

The value at the unit of `A ⊗ 1_x` read in `ℂ` is `unitValC A ⊗ 1_x`, reindexed by the splitting of the coordinates
of the words `w ++ x` (`RecordDatum.unitValC_otensor_oid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

variable (R) in
/-- The splitting of the coordinates of an opened word `w ++ x`. -/
def openedSplitIdx (w x : List (Fin R.letters)) :
    R.Reg × WordIdx R.letterDim (w ++ x) → (R.Reg × WordIdx R.letterDim w) × WordIdx R.letterDim x :=
  fun p => ((p.1, (appendEquiv R.letterDim w x p.2).1), (appendEquiv R.letterDim w x p.2).2)

/-- **An opened map beside the identity of a word at the unit**: `U(A ⊗ 1_x) = U(A) ⊗ 1_x`, reindexed. -/
theorem unitValC_otensor_oid {u v : List (Fin R.letters)} (A : R.OMap u v) (x : List (Fin R.letters)) :
    R.unitValC laws (otensor laws A (oid laws x)) =
      (R.unitValC laws A ⊗ₖ (1 : Matrix (WordIdx R.letterDim x) (WordIdx R.letterDim x) ℂ)).submatrix
        (R.openedSplitIdx v x) (R.openedSplitIdx u x) := by
  ext p q
  simp only [unitValC, Matrix.map_apply, Matrix.submatrix_apply, openedSplitIdx, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [atUnit_otensor_oid laws A x p q, map_mul, apply_ite L.complexEmbedding, map_one, map_zero]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
