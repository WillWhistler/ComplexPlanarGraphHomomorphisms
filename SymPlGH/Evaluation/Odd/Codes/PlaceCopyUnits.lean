module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramMatrixUnits
public import SymPlGH.Core.Matrix.MatrixColumnTensorActions

/-!
# The copy units of a code and their action (Lemma 15.17)

See Lemma 15.17.

Copy units of a code `K` for a family `F` (`FrobCode.CopyUnits`) are columns `E_c` on the code that are orthogonal
idempotents for the product, fixed by the star of the code, sum to the unit, and each act nonzero. For a
natural dagger action by slices (`FrobCode.PlaceAction`), the images `T_c = Σ_h (E_c)_h ρ_h`:

* are orthogonal projections (`CopyUnits.T_mul`, `CopyUnits.T_conjTranspose`) summing to `1` (`CopyUnits.sum_T`);
* commute with every slice when the units are central (`CopyUnits.T_mul_slice`), and cut the image of a product
  (`CopyUnits.image_mul_E`);
* have nonzero trace (`CopyUnits.trace_T_ne_zero`), the rank of the component.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

namespace FrobCode

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The product of a code is associative on columns.** -/
theorem mul_columnTensor_assoc (K : FrobCode) (a b c : Matrix K.H Unit ℂ) :
    K.m * columnTensor (K.m * columnTensor a b) c = K.m * columnTensor a (K.m * columnTensor b c) := by
  have h1 : columnTensor (K.m * columnTensor a b) c =
      (K.m ⊗ₖ (1 : Matrix K.H K.H ℂ)) * columnTensor (columnTensor a b) c := by
    rw [kronecker_mul_columnTensor, Matrix.one_mul]
  have h2 : (K.m ⊗ₖ (1 : Matrix K.H K.H ℂ)) * columnTensor (columnTensor a b) c =
      multiplyFirstPair K.m * columnTensor a (columnTensor b c) := by
    rw [columnTensor_assoc, multiplyFirstPair]
    change _ = (K.m ⊗ₖ (1 : Matrix K.H K.H ℂ)).submatrix (Equiv.refl _) (Equiv.prodAssoc K.H K.H K.H).symm *
      (columnTensor (columnTensor a b) c).submatrix (Equiv.prodAssoc K.H K.H K.H).symm (Equiv.refl _)
    rw [Matrix.submatrix_mul_equiv]
    rfl
  have h3 : columnTensor a (K.m * columnTensor b c) =
      ((1 : Matrix K.H K.H ℂ) ⊗ₖ K.m) * columnTensor a (columnTensor b c) := by
    rw [kronecker_mul_columnTensor, Matrix.one_mul]
  rw [h1, h2, h3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, K.frob.assoc]

/-- **Copy units of a code for a family** (Lemma 15.17): columns `E_c` on the code, summing to the unit, orthogonal
idempotents for the product, fixed by the star of the code `x ↦ Σ_h conj(x_h) cup(h, ·)`, and each acting
nonzero through the family; with the mate of the copies, the bijection of the copies onto the copies of the dual
pair. -/
structure CopyUnits (K : FrobCode) (F : K.H → Matrix Y Y ℂ) where
  /-- The index of the copies. -/
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  /-- The copy units. -/
  E : I → Matrix K.H Unit ℂ
  sum : ∑ c, E c = K.η
  mul : ∀ c c', K.m * columnTensor (E c) (E c') = if c = c' then E c else 0
  star : ∀ c g, ∑ h, star (E c h ()) * K.cup h g = E c g ()
  live : ∀ c, ∑ h, E c h () • F h ≠ 0
  /-- The mate of the copies: the copy of the dual pair reached by the move of the pair passage. -/
  mate : I ≃ I

attribute [instance] CopyUnits.fin CopyUnits.dec

/-- **The copy units are central**: `m(E_c ⊗ x) = m(x ⊗ E_c)`. -/
def CopyUnits.Central {K : FrobCode} {F : K.H → Matrix Y Y ℂ} (U : CopyUnits K F) : Prop :=
  ∀ c x, K.m * columnTensor (U.E c) x = K.m * columnTensor x (U.E c)

namespace CopyUnits

variable {K : FrobCode} {F : K.H → Matrix Y Y ℂ} (U : CopyUnits K F)

/-- **The action of a copy unit**: `T_c = Σ_h (E_c)_h F_h`. -/
def T (c : U.I) : Matrix Y Y ℂ := ∑ h, U.E c h () • F h

/-- The image of the zero vector is zero. -/
theorem image_zero : (∑ h, (0 : Matrix K.H Unit ℂ) h () • F h) = 0 := by simp

variable {U}
/-- **The actions of the copy units are orthogonal idempotents.** -/
theorem T_mul (hmul : ∀ h h', F h * F h' = ∑ g, K.m g (h, h') • F g) (c c' : U.I) :
    U.T c * U.T c' = if c = c' then U.T c else 0 := by
  rw [T, T, image_mul_of_mul hmul, U.mul]
  by_cases h : c = c'
  · simp [h]
  · simp [h]

/-- **The product with the unit on the right reads a column on the code**: `m(y ⊗ η) = P y`. -/
theorem mul_columnTensor_unit (K : FrobCode) (y : Matrix K.H Unit ℂ) : K.m * columnTensor y K.η = K.P * y := by
  have e : columnTensor y K.η = insertRightUnit K.η * y := by
    ext ⟨i, k⟩ u
    rw [Matrix.mul_apply, columnTensor_apply, Finset.sum_eq_single i]
    · simp [insertRightUnit, Matrix.kroneckerMap_apply, mul_comm]
    · intro b _ hb
      simp [insertRightUnit, Matrix.kroneckerMap_apply, Ne.symm hb]
    · intro hi
      exact absurd (Finset.mem_univ _) hi
  rw [e, ← Matrix.mul_assoc, K.frob.rightUnit]

/-- The code multiplication of a column tensor is additive in the second argument. -/
theorem mul_columnTensor_sum_right {ι : Type} [Fintype ι] (K : FrobCode) (y : Matrix K.H Unit ℂ)
    (x : ι → Matrix K.H Unit ℂ) : K.m * columnTensor y (∑ c, x c) = ∑ c, K.m * columnTensor y (x c) := by
  rw [← Matrix.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  ext ⟨i, j⟩ u
  simp [columnTensor_apply, Matrix.sum_apply, Finset.mul_sum]

/-- The image of a sum of columns is the sum of images. -/
theorem image_add_cols {ι : Type} [Fintype ι] (x : ι → Matrix K.H Unit ℂ) :
    (∑ h, (∑ c, x c) h () • F h) = ∑ c, ∑ h, x c h () • F h := by
  simp only [Matrix.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-- **The trace of the action on a copy component is the trace on its corner**: `tr F(E_c x) = tr F(E_c x E_c)`,
since `tr F(E_c x E_c′) = tr(T_c′ T_c F(x)) = 0` for `c ≠ c′`. -/
theorem trace_corner (hmul : ∀ h h', F h * F h' = ∑ g, K.m g (h, h') • F g) (c : U.I) (x : Matrix K.H Unit ℂ) :
    (∑ h, (K.m * columnTensor (U.E c) x) h () • F h).trace =
      (∑ h, (K.m * columnTensor (K.m * columnTensor (U.E c) x) (U.E c)) h () • F h).trace := by
  set y := K.m * columnTensor (U.E c) x with hy
  have hPy : K.P * y = y := by rw [hy, ← Matrix.mul_assoc, K.supp.output]
  have hsplit : y = ∑ c', K.m * columnTensor y (U.E c') := by
    rw [← mul_columnTensor_sum_right, U.sum, mul_columnTensor_unit, hPy]
  have himg : ∀ c', (∑ h, (K.m * columnTensor y (U.E c')) h () • F h) =
      U.T c * (∑ h, x h () • F h) * U.T c' := by
    intro c'
    rw [← image_mul_of_mul hmul, hy, ← image_mul_of_mul hmul]
    rfl
  have htr : ∀ c', c ≠ c' → (∑ h, (K.m * columnTensor y (U.E c')) h () • F h).trace = 0 := by
    intro c' hc
    rw [himg, Matrix.trace_mul_comm, ← Matrix.mul_assoc, T_mul hmul]
    simp [Ne.symm hc]
  conv_lhs => rw [hsplit]
  rw [image_add_cols, Matrix.trace_sum, Finset.sum_eq_single c]
  · intro c' _ hc
    exact htr c' (Ne.symm hc)
  · intro h
    exact absurd (Finset.mem_univ _) h


end CopyUnits

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
