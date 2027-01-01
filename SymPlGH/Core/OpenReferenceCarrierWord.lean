module

public import SymPlGH.Core.SuccessivePassageInterchange

/-!
# A reference passage through two ordered live carriers

The first crossing has a spectator on its right. The second
crosses the base retained from the first cut. The inverse
returns that same base in the opposite crossing order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker

variable {F : Type*} [Field F]

local notation "Id[" A "]" => (1 : Matrix A A F)

/-- Extend the map on the first two factors by an unchanged
last factor in right-associated coordinates. -/
def referenceTrailingIdentity {A B C D : Type*} (M : Matrix (A × B) (C × D) F)
    (X : Type*) [DecidableEq X] : Matrix (A × (B × X)) (C × (D × X)) F :=
  (M ⊗ₖ Id[X]).submatrix (Equiv.prodAssoc A B X).symm (Equiv.prodAssoc C D X).symm

variable {U V W X Y X' Y' : Type*} [Fintype U] [DecidableEq U] [Fintype V] [Fintype W]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']

/-- Pass the base through the first carrier and then the second. -/
def referenceCarrierWordPass (left : Matrix (X × V) (U × X) F)
    (right : Matrix (Y × W) (V × Y) F) : Matrix ((X × Y) × W) (U × (X × Y)) F :=
  (Id[X] ⊗ₖ right).submatrix (Equiv.prodAssoc X Y W) id * referenceTrailingIdentity left Y

omit [DecidableEq U] in
/-- Read the sequential placement by the cabled
passage in the same first- and second-carrier coordinates. -/
theorem referenceCarrierWordPass_eq (left : Matrix (X × U) (U × X) ℂ)
    (right : Matrix (Y × U) (U × Y) ℂ) :
    referenceCarrierWordPass left right = successiveCarrierPassage left right := by
  ext ⟨⟨x₁,y₁⟩,b⟩ ⟨a,⟨x₀,y₀⟩⟩
  rw [successiveCarrierPassage_apply]
  unfold referenceCarrierWordPass
  rw [Matrix.mul_apply]
  change (∑ t : X × (U × Y),
    ((1 : Matrix X X ℂ) x₁ t.1 * right (y₁,b) t.2) *
      (left (t.1,t.2.1) (a,x₀) * (1 : Matrix Y Y ℂ) t.2.2 y₀)) = _
  simp only [Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single x₁]
  · simp only [ite_true, one_mul]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.sum_eq_single y₀]
    · simp [mul_comm (left _ _)]
    · intro t _ different
      simp [different]
    · simp
  · intro x _ different
    simp [Ne.symm different]
  · simp

end SymPlGH.CopyPartition
