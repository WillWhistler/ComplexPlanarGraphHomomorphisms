module

public import SymPlGH.Evaluation.Odd.Structure.DatumComplex
public import SymPlGH.Core.FrobeniusUnitRegularTrace
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjoint
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Record.DatumExpect

/-!
# The two involutions of the reference coincide

Lemma 13.19 (the reference is a special dagger Frobenius algebra in orthonormal
coordinates; `‖1‖² = dim K`, and the unit functional is the standard trace).

The Frobenius form `τ(v) = ⟨1, v⟩` of the reference is the trace of left multiplication, since the unit
has squared norm `dim K` (`Laws.unit_normSq`, `frobeniusUnitValue_eq_leftTrace`); so it is tracial
(`RecordDatum.trace_prod_comm`). Hence the adjoint of a right multiplication is the right
multiplication by the same involution as for left multiplications: `R_z^* = R_{z^*}`
(`RecordDatum.adj_rightMul_star`, `RecordDatum.rstar_eq_star`). The right action of the reference on an
opened word is therefore a `*`-representation for the involution of left multiplication.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)


/-- The Frobenius form `τ(v) = ⟨1, v⟩` of the reference. -/
def frobForm (v : R.Reg → L.K) : L.K := ∑ i, R.conj (R.unit i) * v i

/-- The column of a vector of the reference, read in `ℂ`. -/
def colC (v : R.Reg → L.K) : Matrix R.Reg Unit ℂ := Matrix.of fun i _ => L.complexEmbedding (v i)

/-- The Frobenius left action of a complex column is the complex left multiplication. -/
theorem frobeniusLeftAction_colC (x : R.Reg → L.K) :
    CopyPartition.frobeniusLeftAction R.mulC (R.colC x) = (R.leftMul x).map L.complexEmbedding := by
  ext i b
  simp [CopyPartition.frobeniusLeftAction, CopyPartition.insertLeftUnit, Matrix.mul_apply, colC, mulC,
    Matrix.one_apply, Fintype.sum_prod_type, leftMul_apply]

include laws in
/-- The complex image of the Frobenius form is the unit row applied to the column. -/
theorem frobForm_map (v : R.Reg → L.K) :
    L.complexEmbedding (R.frobForm v) = (R.unitCᴴ * R.colC v) () () := by
  simp [frobForm, unitC, colC, Matrix.mul_apply, map_sum, map_mul, laws.conj_embedding]

include laws in
/-- **The Frobenius form is the trace of left multiplication.** -/
theorem frobForm_eq_trace (v : R.Reg → L.K) :
    L.complexEmbedding (R.frobForm v) = ((R.leftMul v).map L.complexEmbedding).trace := by
  rw [frobForm_map laws, ← frobeniusLeftAction_colC]
  refine CopyPartition.frobeniusUnitValue_eq_leftTrace laws.specialDaggerFrobenius
    (by simp) (by simp) (by simp) (by simp) (by simp) ?_ _ (by simp)
  rw [laws.unit_normSq, Matrix.trace_one]

include laws in
/-- **The Frobenius form is tracial.** -/
theorem trace_prod_comm (x y : R.Reg → L.K) : R.frobForm (R.prod x y) = R.frobForm (R.prod y x) := by
  apply L.complexEmbedding.injective
  rw [frobForm_eq_trace laws, frobForm_eq_trace laws, ← leftMul_mul_leftMul laws,
    ← leftMul_mul_leftMul laws, Matrix.map_mul, Matrix.map_mul, Matrix.trace_mul_comm]

/-- The inner product of the coordinates of the reference. -/
def ip (p q : R.Reg → L.K) : L.K := ∑ i, R.conj (p i) * q i

omit laws in
/-- The inner product moves a matrix to the other side as its record adjoint. -/
theorem ip_mulVec (M : Matrix R.Reg R.Reg L.K) (p q : R.Reg → L.K) :
    R.ip (M *ᵥ p) q = R.ip p (R.adj M *ᵥ q) := by
  simp only [ip, Matrix.mulVec, dotProduct, map_sum, map_mul, adj, Matrix.map_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

include laws in
/-- The inner product is the Frobenius form of the product with the star. -/
theorem ip_eq_frobForm (u v : R.Reg → L.K) : R.ip u v = R.frobForm (R.prod (R.star u) v) := by
  rw [prod_eq_leftMul_mulVec, ← adj_leftMul' laws]
  conv_lhs => rw [← leftMul_mulVec_unit laws u]
  rw [ip_mulVec]
  rfl

include laws in
/-- The star reverses products. -/
theorem star_prod (x y : R.Reg → L.K) : R.star (R.prod x y) = R.prod (R.star y) (R.star x) := by
  apply leftMul_injective laws
  rw [← adj_leftMul' laws, ← leftMul_mul_leftMul laws, ← leftMul_mul_leftMul laws, R.adj_mul,
    adj_leftMul' laws, adj_leftMul' laws]

/-- Right multiplication by `x` applied to `w` is the product `w x`. -/
theorem rightMulR_mulVec (x w : R.Reg → L.K) :
    rightMulR (R.regAlgebra laws) x *ᵥ w = R.prod w x := by
  ext i
  simp only [rightMulR, regAlgebra, Matrix.mulVec, dotProduct, Matrix.of_apply, prod, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit laws in
/-- Matrices with the same inner products against all vectors are equal. -/
theorem matrix_eq_of_ip {M N : Matrix R.Reg R.Reg L.K}
    (h : ∀ w v, R.ip w (M *ᵥ v) = R.ip w (N *ᵥ v)) : M = N := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [ip, Matrix.mulVec, dotProduct, Pi.single_apply] using this

/-- **`R_x^* = R_{x^*}`**: the adjoint of a right multiplication is the right multiplication by the
involution of left multiplications, since the Frobenius form is tracial. -/
theorem adj_rightMul_star (x : R.Reg → L.K) :
    R.adj (rightMulR (R.regAlgebra laws) x) = rightMulR (R.regAlgebra laws) (R.star x) := by
  apply matrix_eq_of_ip
  intro w v
  have h1 : R.ip w (R.adj (rightMulR (R.regAlgebra laws) x) *ᵥ v) =
      R.ip (rightMulR (R.regAlgebra laws) x *ᵥ w) v := (ip_mulVec _ _ _).symm
  rw [h1, rightMulR_mulVec, rightMulR_mulVec, ip_eq_frobForm laws, ip_eq_frobForm laws, star_prod laws,
    R.prod_assoc laws, ← R.prod_assoc laws (R.star w) v, trace_prod_comm laws (R.star x)]

/-- **The two involutions of the reference coincide.** -/
theorem rstar_eq_star (x : R.Reg → L.K) : R.rstar laws x = R.star x :=
  R.rightMulR_injective laws (by rw [← R.adj_rightMul laws, adj_rightMul_star laws])

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
