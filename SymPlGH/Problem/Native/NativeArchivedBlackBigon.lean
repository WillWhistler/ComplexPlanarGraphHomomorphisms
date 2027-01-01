module

public import SymPlGH.Problem.ArchivedHostProduct
public import SymPlGH.Problem.Native.NativeHostProductPassage
public import SymPlGH.Problem.Native.NativeHostCornerMoves

/-!
# Read a black-bigon trace through an archived host product

The two sorted shores use the original row and column projectors.
An old passage through the host is read on the physical leaves
of the selected archive. The old intermediate index is shared
across the two groups.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Record
open scoped BigOperators

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def cornerEmbedding (projection : I → Matrix I I ℂ)
    (total : ∑ i, projection i = 1)
    (orthogonal : ∀ i j, projection i * projection j = if i = j then projection i else 0) :
    (I → ℂ) →+* Matrix I I ℂ where
  toFun f := ∑ i, f i • projection i
  map_one' := by simpa only [Pi.one_apply,one_smul] using total
  map_zero' := by simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero]
  map_add' f g := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_mul' f g := by
    simp only [Pi.mul_apply,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,orthogonal,smul_ite,smul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,smul_smul]
    rw [mul_comm]

theorem rowCorners_total :
    (∑ i : I, checkerboardRowProjection (K := ℂ) i) = 1 := by
  ext a b
  simp only [Matrix.sum_apply,checkerboardRowProjection_apply,Matrix.one_apply]
  by_cases same : a = b
  · subst b
    simp
  · have separates (i : I) : ¬ (a = i ∧ b = i) := fun h => same (h.1.trans h.2.symm)
    simp [same,separates]

theorem columnCorners_total {H : Matrix I I ℂ} (hadamard : H.IsHadamard)
    (live : (Fintype.card I : ℂ) ≠ 0) :
    (∑ i : I, checkerboardColumnProjection H i) = 1 := by
  ext a b
  simp only [Matrix.sum_apply,checkerboardColumnProjection_apply,Matrix.one_apply]
  rw [← Finset.mul_sum]
  have sum : (∑ i, H a i * star (H b i)) =
      (Fintype.card I : ℂ) * (if a = b then 1 else 0) := by
    have entry := congrArg (fun A : Matrix I I ℂ => A a b) hadamard.mul_conjTranspose
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,dotProduct] using entry
  rw [sum,← mul_assoc,inv_mul_cancel₀ live,one_mul]

/-- The source-one regular embedding writes the original
row or column projector at each colour. -/
def checkerboardRegularHost (H : Matrix I I ℂ) (side : Bool) :
    Matrix (I × I) I ℂ :=
  Matrix.of fun a i =>
    if side then checkerboardColumnProjection H i a.1 a.2
    else checkerboardRowProjection (K := ℂ) i a.1 a.2

/-- The regular host embedding of a Hadamard matrix. -/
def checkerboardRegularHostEmbedding {H : Matrix I I ℂ} (hadamard : H.IsHadamard)
    (live : (Fintype.card I : ℂ) ≠ 0) :
    Bool → (I → ℂ) →+* Matrix I I ℂ
  | false => cornerEmbedding checkerboardRowProjection rowCorners_total rowProjection_product
  | true => cornerEmbedding (checkerboardColumnProjection H) (columnCorners_total hadamard live)
      (columnProjection_product hadamard live)

end SymPlGH.TwoSorted
