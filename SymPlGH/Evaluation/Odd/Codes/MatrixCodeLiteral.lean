module

public import SymPlGH.Evaluation.Odd.Codes.MatrixCodeReader
public import SymPlGH.Core.Checkerboard.CheckerboardReverseEndDiagonal
public import SymPlGH.Core.CopyExchangeProjection
public import SymPlGH.Evaluation.Odd.Structure.LiteralBraids
public import SymPlGH.Core.JointRegularCableNaturality
public import SymPlGH.Core.Native.NativeSameClassProduct

@[expose] public section

attribute [local simp] Function.swap

/-!
# The literal family of copy codes (Theorem 13.16, the coordinate rule)

Section 13. The COPY
algebra of a finite set is a `MatrixCode` (`copyCode`), the literal exchanges between such codes
form a `MatrixCodeFamily` (`literalFamily`), a set of the same size passed literally is a carrier
(`literalCarrier`), and the multiplication of the COPY algebra on itself is a reader of it
(`copyReader`), whose projections are the coordinate lines.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Matrix Kronecker

section Literal

variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]

/-- The literal exchange is natural for every map of the passing strand. -/
theorem literal_passNatural {U : Type} [Fintype U] [DecidableEq U] (M : Matrix D U ℂ) :
    MatrixPassNatural (coordinateCodeExchange (D := U) (X := X))
      (coordinateCodeExchange (D := D) (X := X)) M := by
  rw [matrixPassNatural_iff_block]
  intro v u
  simp only [coordinateCodeExchange_block, smul_ite, smul_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- The successive cable of literal exchanges is the literal exchange. -/
theorem successive_literal :
    successiveCablePassage (coordinateCodeExchange (D := D) (X := X))
      (coordinateCodeExchange (D := D) (X := X)) = coordinateCodeExchange (D := D × D) (X := X) := by
  ext ⟨x, a, b⟩ ⟨⟨a', b'⟩, x'⟩
  simp only [successiveCablePassage, coordinateCodeExchange_block]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;>
    simp [ha, hb, coordinateCodeExchange, Matrix.one_apply]

/-- The unit carrier passage of the literal family is the literal exchange. -/
theorem unitCarrier_literal :
    unitCarrierPassage (H := X) = coordinateCodeExchange (D := Unit) (X := X) := by
  ext ⟨x, u⟩ ⟨v, x'⟩
  simp [unitCarrierPassage, coordinateCodeExchange, Matrix.one_apply]

end Literal

section Copy

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The vector of ones, the unit of the COPY algebra. -/
def onesVec (Y : Type) : Matrix Y Unit ℂ := Matrix.of fun _ _ => 1

set_option linter.unusedSimpArgs false in
/-- The COPY product with the vector of ones is special dagger Frobenius. -/
theorem copy_specialDaggerFrobenius :
    SpecialDaggerFrobeniusMatrix (coordinateCopy (C := Y))ᴴ (onesVec Y) 1 where
  leftUnit := by
    ext i j
    rw [coordinateCopy_adjoint_mul_apply]
    simp [insertLeftUnit, onesVec, kroneckerMap_apply, Matrix.one_apply]
  rightUnit := by
    ext i j
    rw [coordinateCopy_adjoint_mul_apply]
    simp [insertRightUnit, onesVec, kroneckerMap_apply, Matrix.one_apply]
  assoc := by
    ext i ⟨a, b, c⟩
    rw [coordinateCopy_adjoint_mul_apply, coordinateCopy_adjoint_mul_apply]
    simp only [multiplyFirstPair, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, id,
      Equiv.prodAssoc_symm_apply, conjTranspose_apply, coordinateCopy]
    simp only [Prod.mk.injEq]
    by_cases ha : i = a <;> by_cases hb : i = b <;> by_cases hc : i = c <;> (try subst_vars) <;>
      simp_all [eq_comm]
  special := by
    rw [conjTranspose_conjTranspose]
    exact coordinateCopy_isometry
  frobenius := by
    rw [conjTranspose_conjTranspose, coordinateCopy_mul_adjoint]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [pairProjection, diagonal_apply, Matrix.mul_apply, multiplyFirstPair, submatrix_apply,
      kroneckerMap_apply, Matrix.one_apply, id, Equiv.prodAssoc_symm_apply, conjTranspose_apply,
      coordinateCopy, Fintype.sum_prod_type, Prod.mk.injEq, apply_ite (star : ℂ → ℂ), star_one,
      star_zero]
    simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h1 : a = b <;> by_cases h2 : c = d <;> by_cases h3 : a = c <;> by_cases h4 : b = c <;>
      (try subst_vars) <;> simp_all [eq_comm]

end Copy

/-- **The COPY algebra of `Fin n`** as a code in matrix coordinates. -/
abbrev copyCode (n : ℕ) : MatrixCode where
  H := Fin n
  P := 1
  m := (coordinateCopy (C := Fin n))ᴴ
  η := onesVec (Fin n)
  idem := Matrix.one_mul 1
  adj := Matrix.conjTranspose_one
  supp :=
    { output := Matrix.one_mul _
      left_input := by rw [Matrix.one_kronecker_one, Matrix.mul_one]
      right_input := by rw [Matrix.one_kronecker_one, Matrix.mul_one]
      unitSupport := Matrix.one_mul _
      leftUnit := copy_specialDaggerFrobenius.leftUnit
      rightUnit := copy_specialDaggerFrobenius.rightUnit
      assoc := copy_specialDaggerFrobenius.assoc }
  frob := copy_specialDaggerFrobenius
  comm x y z := by
    simp only [Matrix.conjTranspose_apply, coordinateCopy, Prod.mk.injEq]
    by_cases hy : y = x <;> by_cases hz : z = x <;> simp [hy, hz]

/-- The literal exchange is a lawful passage of the COPY code. -/
theorem literal_laws (n : ℕ) {X : Type} [Fintype X] [DecidableEq X] :
    PassLaws (copyCode n) (coordinateCodeExchange (D := Fin n) (X := X)) where
  iso := literal_unitary.1
  coiso := literal_unitary.2
  support := by
    change _ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * _
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  mul := by
    rw [successive_literal]
    exact literal_passNatural _
  unit := by
    rw [unitCarrier_literal]
    exact literal_passNatural _

/-- **The literal family**: copy codes of the sizes `n s`, crossing literally. -/
abbrev literalFamily {σ : Type} [Fintype σ] [DecidableEq σ] (n : σ → ℕ) : MatrixCodeFamily σ where
  code s := copyCode (n s)
  T s t := coordinateCodeExchange (D := Fin (n s)) (X := Fin (n t))
  laws s t := literal_laws (n s)
  carrier s t := by
    change _ * ((1 : Matrix (Fin (n s)) (Fin (n s)) ℂ) ⊗ₖ (1 : Matrix (Fin (n t)) (Fin (n t)) ℂ)) =
      ((1 : Matrix (Fin (n t)) (Fin (n t)) ℂ) ⊗ₖ (1 : Matrix (Fin (n s)) (Fin (n s)) ℂ)) * _
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  opposite s t := by rw [literal_adjoint]
  braid s t u := probeHalfBraid_self_literal_literal _
  fixesCopy s := by
    change coordinateCodeExchange * (coordinateCopy (C := Fin (n s)))ᴴᴴ = (coordinateCopy)ᴴᴴ
    rw [Matrix.conjTranspose_conjTranspose]
    ext ⟨a, b⟩ c
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, coordinateCodeExchange, coordinateCopy,
      Matrix.submatrix_apply, Matrix.one_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Prod.mk.injEq, id]
    by_cases ha : a = c <;> by_cases hb : b = c <;> simp [ha, hb, ite_and]

variable {σ : Type} [Fintype σ] [DecidableEq σ] (n : σ → ℕ)

/-- **A carrier passed literally by every code.** -/
def literalCarrier (Y : Type) [Fintype Y] [DecidableEq Y] : (literalFamily n).Carrier Y where
  pass s := coordinateCodeExchange (D := Fin (n s)) (X := Y)
  laws s := literal_laws (n s)
  braid _ _ := probeHalfBraid_self_literal_literal _

/-- The multiplication of the COPY algebra of `Fin k` on itself, `e_h ⊗ e_y ↦ [h = y] e_y`. -/
def copyAction (k : ℕ) : Matrix (Fin k) (Fin k × Fin k) ℂ :=
  Matrix.of fun y p => if p.1 = y ∧ p.2 = y then 1 else 0

/-- The COPY action of a vector is the diagonal matrix. -/
theorem act_copyAction (k : ℕ) (v : Matrix (Fin k) Unit ℂ) :
    act (copyAction k) v = Matrix.diagonal fun y => v y () := by
  ext y y'
  simp only [act, placeVec, copyAction, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.diagonal_apply, ite_and, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  by_cases h : y = y' <;> simp [h, Finset.sum_ite_eq, eq_comm]

/-- **The multiplication reader** of the code `s` on the literally passed carrier of its size. -/
def copyReader (s : σ) : MatrixCodeFamily.Reader (literalCarrier n (Fin (n s))) s where
  ρ := copyAction (n s)
  mul u v := by
    change act _ ((coordinateCopy (C := Fin (n s)))ᴴ * columnTensor u v) = _
    rw [act_copyAction, act_copyAction, act_copyAction, Matrix.diagonal_mul_diagonal]
    congr 1
    funext y
    rw [coordinateCopy_adjoint_mul_apply, columnTensor_apply]
  unit := by
    change act _ (onesVec (Fin (n s))) = 1
    rw [act_copyAction]
    simp [onesVec, Matrix.diagonal_one]
  dagger u := by
    rw [act_copyAction, act_copyAction, Matrix.diagonal_conjTranspose]
    congr 1
    funext h2
    change star (u h2 ()) = ∑ h, star (u h ()) *
      (((coordinateCopy (C := Fin (n s)))ᴴᴴ * onesVec (Fin (n s))) (h, h2) ())
    simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_apply, coordinateCopy, onesVec,
      Matrix.of_apply, mul_one, Prod.mk.injEq]
    simp [Finset.sum_ite_eq, ite_and]
  natural t := by
    change coordinateCodeExchange * _ = _ * successiveCarrierPassage coordinateCodeExchange
      coordinateCodeExchange
    rw [successiveCarrierPassage_coordinateCodeExchange]
    exact coordinateCodeExchange_carrierNatural _

end SymPlGH.Evaluation.Odd.Codes
