module

public import SymPlGH.Problem.Masked.MaskedReferenceFourCycle
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Block resolutions of the fine four-cycle

The passage on the original right colours is the orthogonal sum
of the Hadamard passages on their column classes. Its block
resolutions use the original colour numbering.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
  {C : MaskedHadamardClassNumbering H S} (F : MaskedDoubleHadamardForm C)

local notation "D" => Fin (Fintype.card (Fin q) / S.card)

private def classBlockMap (C : MaskedHadamardClassNumbering H S) :
    (D → Matrix S S ℂ) →+* Matrix (Fin q) (Fin q) ℂ :=
  (Matrix.reindexRingEquiv ℂ ((C.column.trans (Equiv.prodComm D S)).symm)).toRingHom.comp
    (Matrix.blockDiagonalRingHom (α := ℂ) (m := S) (o := D))

private theorem classBlockMap_adjoint (A : D → Matrix S S ℂ) :
    (classBlockMap C A)ᴴ = classBlockMap C (fun i => (A i)ᴴ) := by
  let e := C.column.trans (Equiv.prodComm D S)
  change ((Matrix.blockDiagonal A).submatrix e e)ᴴ =
    (Matrix.blockDiagonal (fun i => (A i)ᴴ)).submatrix e e
  rw [Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose]

private theorem fineFourCycle_classBlock (a b : S) :
    passageBlock F.fineFourCycle a b = classBlockMap C
      (fun j => passageBlock (checkerboardSourceCrossing (F.columnFactor j)ᵀ) a b) := by
  ext z y
  change F.fineFourCycle (z,a) (b,y) =
    if (C.column z).1 = (C.column y).1 then
      passageBlock (checkerboardSourceCrossing (F.columnFactor (C.column z).1)ᵀ) a b
        (C.column z).2 (C.column y).2 else 0
  by_cases same : (C.column z).1 = (C.column y).1
  · simp only [fineFourCycle, Matrix.of_apply, same, ite_true, passageBlock, Matrix.transpose_apply,
      checkerboardSourceCrossing, checkerboardEncoderPhase_apply, star_mul, star_star]
    ring
  · simp [fineFourCycle, same]

/-- The full opposite colour carrier, including every column
class, has the two resolutions of the same fine probe. -/
theorem fineFourCycle_blocks : CheckerboardBlockProjections F.fineFourCycle := by
  let _ : Nonempty S := ⟨C.anchor⟩
  let T (j : D) := checkerboardSourceCrossing (F.columnFactor j)ᵀ
  let φ := classBlockMap C
  have block (a b : S) : passageBlock F.fineFourCycle a b = φ (fun j => passageBlock (T j) a b) :=
    F.fineFourCycle_classBlock a b
  have laws (j : D) : CheckerboardBlockProjections (T j) :=
    checkerboardSourceCrossing_blocks (F.columnHadamard j).transpose
  constructor
  · intro a b
    rw [Matrix.IsHermitian, block, classBlockMap_adjoint]
    exact congrArg φ (funext fun j => (laws j).hermitian a b)
  · intro a b c
    rw [block, block, ← map_mul]
    by_cases same : b = c
    · subst c
      rw [ite_eq_left rfl]
      exact congrArg φ (funext fun j => ((laws j).idempotent a b).eq)
    · rw [ite_eq_right same, ← map_zero φ]
      exact congrArg φ (funext fun j => ((laws j).rowProduct a b c).trans (ite_eq_right same))
  · intro b a c
    rw [block, block, ← map_mul]
    by_cases same : a = c
    · subst c
      rw [ite_eq_left rfl]
      exact congrArg φ (funext fun j => ((laws j).idempotent a b).eq)
    · rw [ite_eq_right same, ← map_zero φ]
      exact congrArg φ (funext fun j => ((laws j).columnProduct b a c).trans (ite_eq_right same))
  · intro a
    simp_rw [block, ← map_sum]
    have all : (∑ b : S, fun j => passageBlock (T j) a b) = 1 := by
      funext j
      simpa only [Finset.sum_apply, Pi.one_apply] using (laws j).rowSum a
    rw [all,map_one]
  · intro b
    simp_rw [block, ← map_sum]
    have all : (∑ a : S, fun j => passageBlock (T j) a b) = 1 := by
      funext j
      simpa only [Finset.sum_apply, Pi.one_apply] using (laws j).columnSum b
    rw [all,map_one]

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm
