module

public import SymPlGH.Evaluation.Odd.Codes.CopyRowAction
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Evaluation.Odd.Record.RefinedPieceReads
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutProduct

/-!
# Matrix facts about the pins of the pieces

Head slices at two copied points as a Kronecker product, nonvanishing of cuts read off their readers and of the cut
by the unit, and the support of a pin on a reader transported along equal spellings. The landing and unit-pin files
of the bent cells use them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- The head slices at two copied points, read through a splitting of the coordinates, are the product of the
passage blocks tensored with the identity. -/
theorem pinHeads_kron {Y Z H K A B : Type}
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
    (M : Matrix (Y × H) (H × Y) ℂ) (N : Matrix (Y × K) (K × Y) ℂ) (a b : H) (c d : K)
    (g : A × B ≃ Y × Z) (f : A → Y) (e : B ≃ Z) (hh : ∀ i j, g (i,j) = (f i, e j)) :
    (placeSlice (copyRowAction M a Z) b * placeSlice (copyRowAction N c Z) d).submatrix g g =
      (passageBlock M a b * passageBlock N c d).submatrix f f ⊗ₖ (1 : Matrix B B ℂ) := by
  rw [placeSlice_copyRowAction, placeSlice_copyRowAction, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  exact kronecker_one_submatrix_prod _ g f e hh

/-- A cut that is the product of the two place cuts is nonzero when a multiple of the reader it cuts is. -/
theorem cut_ne_zero_of_reader {I J : Type} [Fintype I] [Fintype J]
    {f : J ≃ I} {K D U V : Matrix I I ℂ} {A Θ : Matrix J J ℂ}
    (hΘ : Θ = (K * D * U).submatrix f f) (hv : V = K * D) (hn : A * Θ ≠ 0) : V ≠ 0 := by
  intro h
  apply hn
  rw [hΘ, ← hv, h, Matrix.zero_mul]
  exact Matrix.mul_zero A

/-- The cut by the unit of a nonzero map is nonzero. -/
theorem ocut_unit_ne_of_ocut {L : ExactFieldPresentation} {R : RecordDatum L} {u v : List (Fin R.letters)}
    (laws : R.Laws) (f : R.OMap u v) (h : f ≠ 0) : R.ocut R.unit f ≠ 0 := by
  rw [RecordDatum.ocut_unit laws]
  exact h

/-- The support of a pin on a reader, transported along equal spellings of the pin, the reader and the block. -/
theorem pinSupport_of_parts {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {X Y : Matrix A A ℂ} {F P : Matrix B B ℂ} {T U : Matrix (A × B) (A × B) ℂ}
    (hx : X = Y) (ht : T = U) (hf : F = P)
    (hs : (Y ⊗ₖ F) * U = (Y ⊗ₖ (1 : Matrix B B ℂ)) * U) :
    (X ⊗ₖ P) * T = (X ⊗ₖ (1 : Matrix B B ℂ)) * T := by
  rw [hx, ht, ← hf]
  exact hs

end SymPlGH.Evaluation.Odd.Record
