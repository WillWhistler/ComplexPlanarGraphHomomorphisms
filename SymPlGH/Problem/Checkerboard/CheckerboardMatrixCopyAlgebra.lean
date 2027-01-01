module

public import SymPlGH.Problem.Native.NativeSaturatedReader
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCurrentOpposite

/-!
# Matrix multiplication after inserting a physical COPY diagonal
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker Classical

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M]

private def copyDiagonal (c : I) : Matrix I I ℂ :=
  Matrix.diagonal fun x => if x = c then 1 else 0

omit [Fintype I] in
private theorem coordinateCopy_eq_copyDiagonal (u v c : I) :
    coordinateCopy (u,v) c = copyDiagonal c u v := by
  by_cases same : u = v
  · subst v
    simp [coordinateCopy,copyDiagonal]
  · rw [copyDiagonal,Matrix.diagonal_apply_ne _ same]
    unfold coordinateCopy
    exact ite_eq_right (fun e => same ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm))

omit [Fintype M] in
/-- The unnormalized left lift is the ordinary matrix product
after the coordinate diagonal is placed on its first input. -/
theorem matrixHostProduct_coordinateCopy_left (J : Matrix (I×I) M ℂ) :
    matrixHostProductMatrix * (coordinateCopy ⊗ₖ J) = checkerboardCurrentLeftChart 1 J := by
  ext ⟨i,j⟩ ⟨c,m⟩
  let X : Matrix I I ℂ := Matrix.of fun x y => J (x,y) m
  change (matrixHostProductMatrix *ᵥ (coordinateCopy ⊗ₖ J).col (c,m)) (i,j) = _
  have column : (coordinateCopy ⊗ₖ J).col (c,m) = matrixHostPairEntries (copyDiagonal c) X := by
    funext ⟨⟨a,b⟩,⟨d,e⟩⟩
    change coordinateCopy (a,b) c * J (d,e) m = copyDiagonal c a b * J (d,e) m
    rw [coordinateCopy_eq_copyDiagonal]
  rw [column,matrixHostProductMatrix_mulVec]
  simp only [entries,copyDiagonal,Matrix.diagonal_mul,Matrix.of_apply,checkerboardCurrentLeftChart,
    one_smul,ite_mul,one_mul,zero_mul]
  by_cases equal : i = c
  · simp [equal,X]
  · simp [equal,Ne.symm equal]

omit [Fintype M] in
/-- The unnormalized right lift inserts the same coordinate
diagonal on the second input of the matrix product. -/
theorem matrixHostProduct_coordinateCopy_right (J : Matrix (I×I) M ℂ) :
    matrixHostProductMatrix * (J ⊗ₖ coordinateCopy) = checkerboardCurrentRightChart 1 J := by
  ext ⟨i,j⟩ ⟨m,c⟩
  let X : Matrix I I ℂ := Matrix.of fun x y => J (x,y) m
  change (matrixHostProductMatrix *ᵥ (J ⊗ₖ coordinateCopy).col (m,c)) (i,j) = _
  have column : (J ⊗ₖ coordinateCopy).col (m,c) = matrixHostPairEntries X (copyDiagonal c) := by
    funext ⟨⟨a,b⟩,⟨d,e⟩⟩
    change J (a,b) m * coordinateCopy (d,e) c = J (a,b) m * copyDiagonal c d e
    rw [coordinateCopy_eq_copyDiagonal]
  rw [column,matrixHostProductMatrix_mulVec]
  simp only [entries,copyDiagonal,Matrix.mul_diagonal,Matrix.of_apply,checkerboardCurrentRightChart,
    one_smul,mul_ite,mul_one,mul_zero]
  by_cases equal : j = c
  · simp [equal,X]
  · simp [equal,Ne.symm equal]

end SymPlGH.TwoSorted
