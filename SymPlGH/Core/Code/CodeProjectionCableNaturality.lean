module

public import SymPlGH.Core.OrderedCablePassage
public import SymPlGH.Core.SuccessivePassageMatrixPlacement

/-!
# Cabled naturality of a passage coupon

A passage through a pair of consecutive cable labels is built by
placing each adjacent crossing once. The two naturality equations
therefore give naturality of the full passage, with the original
order of all three ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {X A B C : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem reindexPassage_assoc
    (P : Matrix (X × A) (A × X) ℂ) (Q : Matrix (X × B) (B × X) ℂ)
    (R : Matrix (X × C) (C × X) ℂ) :
    reindexMatrixPassage (Equiv.prodAssoc A B C) (successiveCablePassage P (successiveCablePassage Q R)) =
      successiveCablePassage (successiveCablePassage P Q) R := by
  ext ⟨x, ⟨a, b⟩, c⟩ ⟨⟨⟨d, e⟩, f⟩, y⟩
  change (passageBlock P a d * (passageBlock Q b e * passageBlock R c f)) x y =
    ((passageBlock P a d * passageBlock Q b e) * passageBlock R c f) x y
  rw [Matrix.mul_assoc]

omit [DecidableEq X] in
private theorem reindexPassage_assoc_symm
    (P : Matrix (X × A) (A × X) ℂ) (Q : Matrix (X × B) (B × X) ℂ)
    (R : Matrix (X × C) (C × X) ℂ) :
    reindexMatrixPassage (Equiv.prodAssoc A B C).symm (successiveCablePassage (successiveCablePassage P Q) R) =
      successiveCablePassage P (successiveCablePassage Q R) := by
  ext ⟨x, a, b, c⟩ ⟨⟨d, e, f⟩, y⟩
  change ((passageBlock P a d * passageBlock Q b e) * passageBlock R c f) x y =
    (passageBlock P a d * (passageBlock Q b e * passageBlock R c f)) x y
  rw [Matrix.mul_assoc]

variable [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [DecidableEq C] in
/-- Naturality of the two adjacent crossing coupons transports to the
passage through their ordered pair. -/
theorem MatrixPassNatural.successive_cable_coupon
    {P : Matrix (X × A) (A × X) ℂ} {Q : Matrix (X × B) (B × X) ℂ}
    {R : Matrix (X × C) (C × X) ℂ}
    {L : Matrix (C × A) (A × C) ℂ} {M : Matrix (C × B) (B × C) ℂ}
    (left : MatrixPassNatural (successiveCablePassage P R) (successiveCablePassage R P) L)
    (right : MatrixPassNatural (successiveCablePassage Q R) (successiveCablePassage R Q) M) :
    MatrixPassNatural (successiveCablePassage (successiveCablePassage P Q) R)
      (successiveCablePassage R (successiveCablePassage P Q)) (successiveCablePassage L M) := by
  have rightPlaced := ((MatrixPassNatural.one P).kronecker right).reindex
    (Equiv.prodAssoc A B C) (Equiv.refl (A × (C × B)))
  change MatrixPassNatural
    (reindexMatrixPassage (Equiv.prodAssoc A B C) (successiveCablePassage P (successiveCablePassage Q R)))
    (successiveCablePassage P (successiveCablePassage R Q))
    (((1 : Matrix A A ℂ) ⊗ₖ M).submatrix id (Equiv.prodAssoc A B C)) at rightPlaced
  rw [reindexPassage_assoc] at rightPlaced
  have leftPlaced := (left.kronecker (MatrixPassNatural.one Q)).reindex
    (Equiv.prodAssoc A C B).symm (Equiv.prodAssoc C A B).symm
  rw [reindexPassage_assoc_symm, reindexPassage_assoc_symm] at leftPlaced
  rw [successiveCablePassage_eq_placements L M]
  exact leftPlaced.mul rightPlaced

omit [DecidableEq B] in
/-- Compressing a passage along its isometric natural inclusion
recovers the original small passage. -/
theorem MatrixPassNatural.compress_eq
    {source : Matrix (X × A) (A × X) ℂ} {target : Matrix (X × B) (B × X) ℂ}
    {J : Matrix B A ℂ} (natural : MatrixPassNatural source target J) (iso : Jᴴ * J = 1) :
    ((1 : Matrix X X ℂ) ⊗ₖ Jᴴ) * (target * (J ⊗ₖ (1 : Matrix X X ℂ))) = source := by
  rw [natural, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, iso,
    Matrix.one_kronecker_one, Matrix.one_mul]

end SymPlGH.CopyPartition
