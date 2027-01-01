module

public import SymPlGH.Core.RestrictedProbePassageLaw
public import SymPlGH.Core.RestrictedProbePassageUnitary
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality

/-!
# Restriction of passages to a physical carrier projection

An isometric inclusion reads the supplied two-sided support
relation at every ordered cable address. Compressing a product
of passages then gives the product of the compressed passages.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {V A B : Type*} [Fintype V] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

/-- The physical output support makes every cable block preserve the
range, with its original input and output labels. -/
theorem restrictProbePassage_block_slide_of_projection
    (H : Matrix (V × A) (A × V) ℂ) (J : Matrix V B ℂ) (iso : Jᴴ * J = 1)
    (support : H * ((1 : Matrix A A ℂ) ⊗ₖ (J * Jᴴ)) =
      ((J * Jᴴ) ⊗ₖ (1 : Matrix A A ℂ)) * H) (a b : A) :
    passageBlock H a b * J = J * passageBlock (restrictProbePassage J H) a b := by
  have commute := (matrixCarrierNaturality_iff_block H H (J * Jᴴ)).mp support a b
  rw [restrictProbePassage_block]
  calc
    _ = passageBlock H a b * ((J * Jᴴ) * J) := by rw [Matrix.mul_assoc J, iso, Matrix.mul_one]
    _ = (passageBlock H a b * (J * Jᴴ)) * J := (Matrix.mul_assoc _ _ _).symm
    _ = _ := by rw [commute]; simp only [Matrix.mul_assoc]

variable [DecidableEq V]

/-- Full unitary passage restricts to the selected carrier range. -/
theorem restrictProbePassage_unitary_of_projection
    (H : Matrix (V × A) (A × V) ℂ) (J : Matrix V B ℂ) (iso : Jᴴ * J = 1)
    (Hiso : Hᴴ * H = 1)
    (support : H * ((1 : Matrix A A ℂ) ⊗ₖ (J * Jᴴ)) =
      ((J * Jᴴ) ⊗ₖ (1 : Matrix A A ℂ)) * H) :
    let E := restrictProbePassage J H
    Eᴴ * E = 1 ∧ E * Eᴴ = 1 := by
  apply restrictProbePassage_unitary J iso H Hiso
  intro a b v
  refine ⟨passageBlock (restrictProbePassage J H) a b *ᵥ v, ?_⟩
  rw [Matrix.mulVec_mulVec, restrictProbePassage_block_slide_of_projection H J iso support,
    ← Matrix.mulVec_mulVec]

end SymPlGH.CopyPartition
