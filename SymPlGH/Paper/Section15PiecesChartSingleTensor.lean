module

public import SymPlGH.Paper.Section15PiecesChartSingleton

/-!
# Appending a unit to the realized chart
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

section
variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

private theorem chart_assoc_trivial (F : Matrix (X × Z) (X × Y) ℂ) :
    ((1 : Matrix ((X × Z) × Unit) ((X × Z) × Unit) ℂ).submatrix (Equiv.prodAssoc X Z Unit).symm id) *
      ((F ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        ((1 : Matrix (X × Y × Unit) (X × Y × Unit) ℂ).submatrix (Equiv.prodAssoc X Y Unit) id)) =
      F.submatrix (Equiv.prodCongr (Equiv.refl X) (Equiv.prodPUnit Z))
        (Equiv.prodCongr (Equiv.refl X) (Equiv.prodPUnit Y)) := by
  ext ⟨a, b, ⟨⟩⟩ ⟨c, d, ⟨⟩⟩
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_and]

/-- Adjoin an empty word beside each wire of a realisable map. -/
theorem chart_singleton_tensor {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr}
    (A : WordChart R X) (B : WordChart R Y) (C : WordChart R Z) (N : WordChart R Unit)
    (hA : A.Realisable A 1) (hB : B.Realisable B 1) (hC : C.Realisable C 1)
    (hN : N.Realisable N 1) (F : Matrix (X × Z) (X × Y) ℂ)
    (hF : (A.tensor B).Realisable (A.tensor C) F) :
    (A.tensor (B.tensor N)).Realisable (A.tensor (C.tensor N))
      (F.submatrix (Equiv.prodCongr (Equiv.refl X) (Equiv.prodPUnit Z))
        (Equiv.prodCongr (Equiv.refl X) (Equiv.prodPUnit Y))) := by
  rw [← chart_assoc_trivial]
  exact ((hA.assoc_symm hB hN).comp (hF.tensor hN)).comp (hA.assoc hC hN)
end
end SymPlGH.Paper.Section15Steps

