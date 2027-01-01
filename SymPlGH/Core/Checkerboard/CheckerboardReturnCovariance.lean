module

public import SymPlGH.Core.Checkerboard.CheckerboardCompleteEncoder
public import Mathlib.Analysis.Matrix.PosDef
public import SymPlGH.Core.MixedProbeCopyNaturality

/-!
# The two covariances of the whole checkerboard return

Orthogonal blocks in a column kill off-diagonal output terms.
On the input side, orthogonal blocks in a row reduce the trace
to the diagonal of the two phase matrices' product. On either
diagonal the blocked norm is the overlap with the original map.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {C X : Type*} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]

/-- A passage which is natural for the special commutative
Frobenius structure has these block resolutions in a colour basis. -/
structure CheckerboardBlockProjections (pass : Matrix (X × C) (C × X) ℂ) : Prop where
  hermitian : ∀ a x, (passageBlock pass a x).IsHermitian
  rowProduct : ∀ a x z, passageBlock pass a x * passageBlock pass a z =
    if x = z then passageBlock pass a x else 0
  columnProduct : ∀ x a c, passageBlock pass a x * passageBlock pass c x =
    if a = c then passageBlock pass a x else 0
  rowSum : ∀ a, ∑ x, passageBlock pass a x = 1
  columnSum : ∀ x, ∑ a, passageBlock pass a x = 1

/-- Each block of a passage with projection blocks is idempotent. -/
theorem CheckerboardBlockProjections.idempotent {pass : Matrix (X × C) (C × X) ℂ}
    (blocks : CheckerboardBlockProjections pass) (a x : C) :
    IsIdempotentElem (passageBlock pass a x) :=
  (blocks.rowProduct a x x).trans (ite_eq_left rfl)

/-- A unitary passage natural for the COPY product and the
uniform unit supplies both orthogonal resolutions. -/
theorem checkerboardBlockProjections_of_copyNatural
    (pass : Matrix (X × C) (C × X) ℂ) (iso : passᴴ * pass = 1) (coiso : pass * passᴴ = 1)
    (copy : MatrixPassNatural (successiveCablePassage pass pass) pass (coordinateCopy (C := C))ᴴ)
    (unit : ∀ a, ∑ x, passageBlock pass a x = 1) :
    CheckerboardBlockProjections pass := by
  have projection := passageBlock_projection_of_copyNatural pass coiso copy
  have herm (a x : C) := (projection a x).1
  have column := passageBlock_columnUnit pass iso herm unit
  exact ⟨herm, passageBlock_mul_of_copyNatural pass copy,
    fun x => product_eq_of_projection_sum (fun a => passageBlock pass a x)
      (fun a => herm a x) (fun a => (projection a x).2) (column x), unit, column⟩

variable {H : Matrix C C ℂ} (hadamard : H.IsHadamard)
variable {pass : Matrix (X × C) (C × X) ℂ} (blocks : CheckerboardBlockProjections pass)
variable (E : Matrix X C ℂ)

end SymPlGH.CopyPartition
