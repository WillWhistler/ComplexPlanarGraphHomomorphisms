module

public import SymPlGH.Problem.Marked.MarkedOperatorCup
public import SymPlGH.Core.BalancedCarrierMultiplication
public import SymPlGH.Core.CoordinateDualCup

/-!
# A native cup from a supported return

A placed identity on a supported word bends to the cup in its
basis and conjugate basis. The original marks and currents are
inherited. Its scalar includes the square root of the supported
dimension when read against a normalized cup.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition
open scoped Classical BigOperators Kronecker

variable {a : ℕ} {C W : Type}

def cupAssignments : ((Fin a → C) × (Fin a → C)) ≃ (Fin (a+a) → C) where
  toFun p := Fin.append p.1 (p.2 ∘ Fin.rev)
  invFun f := (f ∘ Fin.castAdd a,fun i => f (Fin.natAdd a i.rev))
  left_inv p := by
    apply Prod.ext
    · exact funext (Fin.append_left _ _)
    · funext i
      simp only [Fin.append_right,Function.comp_apply,Fin.rev_rev]
  right_inv f := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left,Fin.append_right,Function.comp_apply,Fin.rev_rev]

/-- Insert the primal chart and its conjugate on the two output
intervals in the bent contour. -/
def bentCupInclusion (J : Matrix (Fin a → C) W ℂ) : Matrix (Fin (a+a) → C) (W × W) ℂ :=
  (J ⊗ₖ (J.map (starRingEnd ℂ))).submatrix cupAssignments.symm (Equiv.refl (W×W))

/-- The bent cup inclusion of `J` has entry `J(x, i) · conj(J(y, j))` at the word `x` followed by
    `y` reversed and the index `(i, j)`. -/
theorem bentCupInclusion_apply (J : Matrix (Fin a → C) W ℂ) (x y : Fin a → C) (i j : W) :
    bentCupInclusion J (Fin.append x (y ∘ Fin.rev)) (i,j) = J x i * star (J y j) := by
  have args : cupAssignments.symm (Fin.append x (y ∘ Fin.rev)) = (x,y) :=
    cupAssignments.symm_apply_apply (x,y)
  change J (cupAssignments.symm (Fin.append x (y ∘ Fin.rev))).1 i *
    star (J (cupAssignments.symm (Fin.append x (y ∘ Fin.rev))).2 j) = _
  rw [args]

variable [Fintype C] [Fintype W]
omit [Fintype W] in
/-- The reversed conjugate chart is again an isometric inclusion
on the complete product code. -/
theorem bentCupInclusion_isometry (J : Matrix (Fin a → C) W ℂ) (unit : Jᴴ * J = 1) :
    (bentCupInclusion J)ᴴ * bentCupInclusion J = 1 := by
  let K := J.map (starRingEnd ℂ)
  have conjugated : Kᴴ * K = 1 := by
    have transpose : Kᴴ = (Jᴴ).map (starRingEnd ℂ) := by
      ext i j
      rfl
    rw [transpose,show K = J.map (starRingEnd ℂ) from rfl,← Matrix.map_mul,unit]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  unfold bentCupInclusion
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,unit,conjugated,Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv _


namespace MarkedRectangularOperator

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin a → Bool} {current : Fin a → R.PortCurrent}
  (T : MarkedRectangularOperator R word word current current)
  (read : P.field.K →+* ℂ) (J : Matrix (Fin a → Fin l ⊕ Fin r) W ℂ) (scalar : ℂ)

/-- The native bend reads the supported normalized cup with
its exact physical scalar, even at the full ambient pins. -/
theorem table_bendInput_supported [Nonempty W]
    (projection : T.table.map read = scalar • (J * Jᴴ)) :
    let mass := balancedCopyScale (Fintype.card W)
    ∀ pins : Fin (a+a) → Fin l ⊕ Fin r,
      read (T.bendInput.table pins Fin.elim0) = (scalar * mass) *
        (bentCupInclusion J * (mass⁻¹ • (coordinateCupColumn : Matrix (W×W) Unit ℂ))) pins () := by
  dsimp only
  intro pins
  let x := (cupAssignments.symm pins).1
  let y := (cupAssignments.symm pins).2
  have pasted : Fin.append x (y ∘ Fin.rev) = pins := cupAssignments.apply_symm_apply pins
  rw [← pasted,T.table_bendInput]
  have chart : read (T.table x y) = scalar * (J * Jᴴ) x y :=
    congrFun (congrFun projection x) y
  first | rw [chart,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul] | (rw [chart]; dsimp only; rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul])
  have norm := balancedCopyScale_ne_zero (Fintype.card W) Fintype.card_pos
  have merged : (bentCupInclusion J * (coordinateCupColumn : Matrix (W×W) Unit ℂ))
      (Fin.append x (y ∘ Fin.rev)) () = (J * Jᴴ) x y := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.mul_apply]
    simp only [bentCupInclusion_apply,coordinateCupColumn,Matrix.of_apply,Matrix.conjTranspose_apply,
      mul_ite,mul_one,mul_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ different
      simp [different.symm]
    · simp
  rw [merged,mul_assoc scalar,← mul_assoc (balancedCopyScale (Fintype.card W)),mul_inv_cancel₀ norm,one_mul]

end MarkedRectangularOperator
end SymPlGH.TwoSorted
