module

public import SymPlGH.Core.Matrix.MatrixIdempotentRankFactorization
public import SymPlGH.Core.Matrix.MatrixStochasticClassAverage
public import SymPlGH.Core.Checkerboard.CheckerboardRankOnePassages

/-!
# The original Schur rectangle on one maximal code

The block projection at one pair of physical colours is already
provided by the current chart. At one pair of code labels the
same rectangle is a Schur product. The uniform class sizes and
constant atom diagonals make each such product a projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.CopyPartition

open Matrix SymPlGH.Core
open scoped Classical Matrix

variable {I : Type} [Fintype I]
  (classes : Setoid I) (width : ℕ) (positive : 0 < width)
  (sizes : ∀ i, (matrixAverageClass classes i).card = width)

include positive sizes in
private theorem classProjection_through (P : Matrix I I ℂ) (idem : P * P = P)
    (diagonal : ∀ i, P i i = (width : ℂ)⁻¹)
    (off : ∀ i j, ¬ classes.r i j → P i j = 0)
    (x y z : I) (hx : classes.r z x) (hy : classes.r z y) :
    P x z * P z y = (width : ℂ)⁻¹ * P x y := by
  let ys := matrixAverageClass classes z
  let X := {t // t ∈ ys}
  let B := P.submatrix (Subtype.val : X → I) (Subtype.val : X → I)
  have hit (t : X) : classes.r z t.val := (mem_matrixAverageClass classes).mp t.property
  have bIdem : B * B = B := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k : X, P i.val k.val * P k.val j.val) = P i.val j.val
    calc
      _ = ∑ k ∈ ys, P i.val k * P k j.val := Finset.sum_coe_sort ys _
      _ = ∑ k, P i.val k * P k j.val := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ outside
        rw [off _ _ (fun h => outside ((mem_matrixAverageClass classes).mpr (classes.trans (hit i) h))),zero_mul]
      _ = _ := congrFun₂ idem i.val j.val
  have live : (width : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have trace : B.trace = 1 := by
    rw [Matrix.trace]
    change (∑ i : X, P i.val i.val) = 1
    have count : Fintype.card X = width := (Fintype.card_coe ys).trans (sizes z)
    simp only [diagonal,Finset.sum_const,Finset.card_univ,count,nsmul_eq_mul]
    exact mul_inv_cancel₀ live
  have rank : B.rank = 1 := by
    exact_mod_cast (Core.matrixIdempotent_trace_eq_rank B bIdem).symm.trans trace
  let p : X := ⟨z,(mem_matrixAverageClass classes).mpr (classes.refl _)⟩
  let left : Fin 2 → X := ![⟨x,(mem_matrixAverageClass classes).mpr hx⟩,p]
  let right : Fin 2 → X := ![⟨y,(mem_matrixAverageClass classes).mpr hy⟩,p]
  let A := B.submatrix left right
  have det : A.det = 0 := by
    by_contra nz
    have bound := Matrix.rank_submatrix_le B left right
    rw [Matrix.rank_of_det_ne_zero nz,rank,Fintype.card_fin] at bound
    omega
  rw [Matrix.det_fin_two] at det
  change P x y * P z z - P x z * P z y = 0 at det
  rw [diagonal,sub_eq_zero,mul_comm (P x y)] at det
  exact det.symm

/-- The code-label block is the normalized Schur product of the
original two atom projections, including its support class. -/
def codeSchurBlock (width : ℕ) (A B : Matrix I I ℂ) : Matrix I I ℂ :=
  fun x y => (width : ℂ) * star (A x y) * B x y

omit [Fintype I] in
private theorem codeSchurBlock_hermitian (width : ℕ) {A B : Matrix I I ℂ}
    (a : A.IsHermitian) (b : B.IsHermitian) : (codeSchurBlock width A B).IsHermitian := by
  ext x y
  change star ((width : ℂ) * star (A y x) * B y x) = (width : ℂ) * star (A x y) * B x y
  have aRead : star (A y x) = A x y := congrFun₂ a x y
  have bRead : star (B y x) = B x y := congrFun₂ b x y
  rw [star_mul,star_mul,star_natCast,star_star,bRead,← aRead,star_star]
  ring

include positive sizes in
/-- Normalizing the Schur product by the actual class width
makes it a projection on every supported component. -/
theorem codeSchurBlock_projection (A B : Matrix I I ℂ)
    (aHerm : A.IsHermitian) (bHerm : B.IsHermitian) (aSquare : A*A=A) (bSquare : B*B=B)
    (aDiag : ∀ i, A i i = (width : ℂ)⁻¹) (bDiag : ∀ i, B i i = (width : ℂ)⁻¹)
    (aOff : ∀ i j, ¬ classes.r i j → A i j = 0) (bOff : ∀ i j, ¬ classes.r i j → B i j = 0) :
    (codeSchurBlock width A B).IsHermitian ∧ IsIdempotentElem (codeSchurBlock width A B) := by
  refine ⟨codeSchurBlock_hermitian width aHerm bHerm,?_⟩
  let E := codeSchurBlock width A B
  have outside (x y : I) (off : ¬classes.r x y) : E x y = 0 := by
    change (width : ℂ) * star (A x y) * B x y = 0
    rw [bOff x y off,mul_zero]
  change E * E = E
  ext x y
  rw [Matrix.mul_apply]
  by_cases within : classes.r x y
  · let ys := matrixAverageClass classes x
    have hit (z : I) (hz : z ∈ ys) : E x z * E z y = (width : ℂ)⁻¹ * E x y := by
      have near : classes.r z x := classes.symm ((mem_matrixAverageClass classes).mp hz)
      have far : classes.r z y := classes.trans near within
      have u := classProjection_through classes width positive sizes A aSquare aDiag aOff x y z near far
      have v := classProjection_through classes width positive sizes B bSquare bDiag bOff x y z near far
      have live : (width : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
      calc
        _ = (width : ℂ)^2 * star (A x z * A z y) * (B x z * B z y) := by
          simp only [E,codeSchurBlock,star_mul]; ring
        _ = _ := by
          rw [u,v,star_mul,star_inv₀,star_natCast]
          dsimp only [E,codeSchurBlock]
          field_simp
    calc
      _ = ∑ z ∈ ys, E x z * E z y := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro z _ off
        rw [outside x z (fun h => off ((mem_matrixAverageClass classes).mpr h)),zero_mul]
      _ = _ := by
        rw [Finset.sum_congr rfl hit,Finset.sum_const,nsmul_eq_mul,show ys.card = width from sizes x,← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr positive.ne'),one_mul]
  · rw [outside x y within]
    apply Finset.sum_eq_zero
    intro z _
    by_cases near : classes.r x z
    · rw [outside z y (fun far => within (classes.trans near far)),mul_zero]
    · rw [outside x z near,zero_mul]

end SymPlGH.CopyPartition
