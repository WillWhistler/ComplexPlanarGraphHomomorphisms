module

public import SymPlGH.Core.HadamardClassReaderBasis

/-!
# The double-Hadamard coordinates of the source map

The source entries factor into a matrix on each row class and
a matrix on each column class. Multiplying by the adjoint of
the normalized column-class chart cancels the latter factors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {D L : Type*} [Fintype D] [Fintype L] [DecidableEq D] [DecidableEq L]

/-- The interaction in its row-class and column-class coordinates. -/
def doubleHadamardTable (K : L → Matrix D D ℂ) (A : D → Matrix L L ℂ) :
    Matrix (D × L) (D × L) ℂ :=
  Matrix.of fun x y => K x.2 x.1 y.1 * A y.1 x.2 y.2

/-- The source map on these coordinates, normalized by the full order. -/
def doubleHadamardSource (K : L → Matrix D D ℂ) (A : D → Matrix L L ℂ) :
    Matrix (D × L) (D × L) ℂ :=
  hadamardClassScale (D × L) • doubleHadamardTable K A

/-- Transform each original column class by its own normalized
Hadamard factor, in the order `(column class, row class)`. -/
def doubleHadamardColumnChart (A : D → Matrix L L ℂ) :
    Matrix (D × L) (D × L) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then hadamardClassScale L * A x.1 x.2 y.2 else 0

omit [DecidableEq D] [DecidableEq L] in
/-- Normalizing the two factors separately gives the normalization
for the combined colour set. -/
theorem hadamardClassScale_prod :
    hadamardClassScale (D × L) = hadamardClassScale D * hadamardClassScale L := by
  unfold hadamardClassScale
  rw [Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, Complex.ofReal_mul]

/-- In the column chart the source acts separately on each row
class, by its normalized square Hadamard matrix. -/
theorem doubleHadamardSource_mul_chartAdjoint
    (K : L → Matrix D D ℂ) (A : D → Matrix L L ℂ) (hadamard : ∀ j, (A j).IsHadamard) :
    doubleHadamardSource K A * (doubleHadamardColumnChart A)ᴴ =
      Matrix.blockDiagonal (fun l => hadamardClassScale D • K l) := by
  ext ⟨x, l⟩ ⟨a, b⟩
  let s := hadamardClassScale D
  let t := hadamardClassScale L
  have value (j : D) (z : L) :
      doubleHadamardSource K A (x, l) (j, z) *
        (doubleHadamardColumnChart A)ᴴ (j, z) (a, b) =
      if j = a then s * t * t * K l x a * (A a l z * star (A a b z)) else 0 := by
    rw [Matrix.conjTranspose_apply]
    by_cases same : j = a
    · subst j
      simp only [doubleHadamardSource, Matrix.smul_apply, smul_eq_mul, doubleHadamardTable,
        doubleHadamardColumnChart, Matrix.of_apply, ite_true, hadamardClassScale_prod, star_mul,
        hadamardClassScale_adjoint, s, t]
      ring
    · simp [doubleHadamardColumnChart, same, Ne.symm same]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [value]
  rw [Finset.sum_eq_single a]
  · simp only [ite_true, ← Finset.mul_sum]
    change s * t * t * K l x a * (A a * (A a)ᴴ) l b = _
    rw [(hadamard a).mul_conjTranspose, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Matrix.blockDiagonal_apply']
    by_cases same : l = b
    · have live : (Fintype.card L : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨l⟩).ne'
      simp only [same, ite_true, mul_one, Matrix.smul_apply, smul_eq_mul]
      calc
        _ = (t * t * (Fintype.card L : ℂ)) * (s * K b x a) := by ring
        _ = _ := by rw [show t * t = (Fintype.card L : ℂ)⁻¹ from hadamardClassScale_mul_self,
          inv_mul_cancel₀ live, one_mul]
    · simp [same]
  · intro j _ off
    simp [off]
  · simp

end SymPlGH.CopyPartition
