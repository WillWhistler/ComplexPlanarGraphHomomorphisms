module

public import SymPlGH.Evaluation.Odd.Structure.OpenedAlgebra
public import SymPlGH.Core.GroupedReferenceFrobenius
public import SymPlGH.Core.FrobeniusUnitRegularTrace

/-!
# The opened algebra is special dagger Frobenius with the standard form (Lemma 15.16)

`m_abs m_abs^* = F(r)F(r)^* = I`, so `m_abs` is special; it is a dagger Frobenius product as well, and with the
mirror law `N` is a special dagger Frobenius algebra, so the squared norm of the unit is `dim N`; equality holds in
every block, and the form is `n Tr` (Lemma 15.16).

Over `ℂ`, with the passage `c : K ⊗ Y → Y ⊗ K` unitary and its inverse `cᴴ`, the opened algebra
`N = F(A)` (`openedMul m cᴴ μ`) is the grouped product `(m ⊗ μ)(I ⊗ cᴴ ⊗ I)` of the two algebras
through `c` (`openedMul_eq_groupedProduct`). When `K` and `A` are special dagger Frobenius and `c`
passes the coproducts and units of both, the grouped product is special dagger Frobenius
(`groupedReferenceCopy_specialFrobenius`), so `N` is (`opened_specialDaggerFrobenius`). When the
units have squared norms `dim K` and `dim A`, the unit functional of `N` is the trace of the left
regular representation (`frobeniusUnitValue_eq_leftTrace`): the Frobenius form of `N` is
the standard one, `n Tr` on every simple block (`opened_unitValue_eq_leftTrace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- **The opened product is the grouped product** of `K` and `A` through `c`. -/
theorem openedMul_eq_groupedProduct (m : Matrix G (G × G) ℂ) (c : Matrix (Y × G) (G × Y) ℂ)
    (μ : Matrix Y (Y × Y) ℂ) :
    openedMul m cᴴ μ = (groupedReferenceCopy mᴴ μᴴ c)ᴴ := by
  ext ⟨i, y''⟩ ⟨⟨a, y⟩, ⟨b, y₁⟩⟩
  simp only [openedMul, groupedReferenceCopy, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Fintype.sum_prod_type]
  simp only [Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply, star_sum,
    ite_mul, one_mul, zero_mul]
  conv_rhs => rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
  conv_rhs => rw [Finset.sum_eq_single y₁ (fun x₃ _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [ite_true, mul_one, star_mul', star_star]
  ring

/-- **The opened algebra is special dagger Frobenius** (Lemma 15.16), when `K` and `A` are and the
passage `c` is unitary and passes the coproducts and units of both. -/
theorem opened_specialDaggerFrobenius (m : Matrix G (G × G) ℂ) (c : Matrix (Y × G) (G × Y) ℂ)
    (μ : Matrix Y (Y × Y) ℂ) (u : Matrix G Unit ℂ) (v : Matrix Y Unit ℂ)
    (lK : SpecialDaggerFrobeniusMatrix m u 1) (lA : SpecialDaggerFrobeniusMatrix μ v 1)
    (iso : cᴴ * c = 1) (coiso : c * cᴴ = 1)
    (natK : MatrixPassNatural c (successiveCablePassage c c) mᴴ)
    (natA : MatrixPassNatural cᴴ (successiveCablePassage cᴴ cᴴ) μᴴ)
    (unitK : MatrixPassNatural unitCarrierPassage c u)
    (unitA : MatrixPassNatural unitCarrierPassage cᴴ v) :
    SpecialDaggerFrobeniusMatrix (openedMul m cᴴ μ) (columnTensor u v) 1 := by
  rw [openedMul_eq_groupedProduct]
  exact groupedReferenceCopy_specialFrobenius mᴴ μᴴ c u v
    (by rw [Matrix.conjTranspose_conjTranspose]; exact lK)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact lA) iso coiso natK natA unitK unitA

omit [DecidableEq G] [DecidableEq Y] in
/-- The squared norm of the unit of the opened algebra is the product of the squared norms. -/
theorem columnTensor_unitNormSq (u : Matrix G Unit ℂ) (v : Matrix Y Unit ℂ) :
    ((columnTensor u v)ᴴ * columnTensor u v) () () = (uᴴ * u) () () * (vᴴ * v) () () := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, columnTensor_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum, star_mul']
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The Frobenius form of the opened algebra is the standard one** (Lemma 15.16). When the units of
`K` and `A` have squared norms `dim K` and `dim A`, pairing with the unit of `N` is the trace of the
left regular representation of `N`, i.e. `n Tr` on every simple block `M_n`. -/
theorem opened_unitValue_eq_leftTrace (m : Matrix G (G × G) ℂ) (c : Matrix (Y × G) (G × Y) ℂ)
    (μ : Matrix Y (Y × Y) ℂ) (u : Matrix G Unit ℂ) (v : Matrix Y Unit ℂ)
    (lK : SpecialDaggerFrobeniusMatrix m u 1) (lA : SpecialDaggerFrobeniusMatrix μ v 1)
    (iso : cᴴ * c = 1) (coiso : c * cᴴ = 1)
    (natK : MatrixPassNatural c (successiveCablePassage c c) mᴴ)
    (natA : MatrixPassNatural cᴴ (successiveCablePassage cᴴ cᴴ) μᴴ)
    (unitK : MatrixPassNatural unitCarrierPassage c u)
    (unitA : MatrixPassNatural unitCarrierPassage cᴴ v)
    (normK : (uᴴ * u) () () = Fintype.card G) (normA : (vᴴ * v) () () = Fintype.card Y)
    (a : Matrix (G × Y) Unit ℂ) :
    ((columnTensor u v)ᴴ * a) () () = (frobeniusLeftAction (openedMul m cᴴ μ) a).trace := by
  have laws := opened_specialDaggerFrobenius m c μ u v lK lA iso coiso natK natA unitK unitA
  refine frobeniusUnitValue_eq_leftTrace laws Matrix.conjTranspose_one (Matrix.one_mul _)
    (by rw [Matrix.one_kronecker_one, Matrix.mul_one]) (by rw [Matrix.one_kronecker_one, Matrix.mul_one])
    (Matrix.one_mul _) ?_ a (Matrix.one_mul _)
  rw [columnTensor_unitNormSq, normK, normA, Matrix.trace_one, Fintype.card_prod, Nat.cast_mul]

end SymPlGH.Evaluation.Odd.Structure
