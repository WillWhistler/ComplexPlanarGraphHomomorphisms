module

public import SymPlGH.Core.Native.NativeTraceChartSpan
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCurrentConstruction

/-!
# The ordinary trace mates of the original same-shore passage
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open CopyPartition
open scoped Matrix

variable {C A M : Type} [Fintype C] [DecidableEq C] [Fintype A] [Fintype M]

private theorem ownBack_read {N : Type}
    (scale : ℂ) (J : Matrix (C × C) N ℂ) (a b : N) (x y : C) :
    checkerboardCurrentOppositePassage scale J (b,y) (x,a) =
      (star scale * scale) * (star (J (x,y) b) * J (x,y) a) := by
  classical
  simp only [checkerboardCurrentOppositePassage,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.conjTranspose_apply,checkerboardCurrentLeftChart,checkerboardCurrentRightChart,
    Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
  rw [Finset.sum_eq_single x]
  · simp only [ite_true]
    rw [Finset.sum_eq_single y]
    · simp only [ite_true,star_mul]
      ring
    · intro j _ off
      simp [Ne.symm off]
    · simp
  · intro i _ off
    simp [Ne.symm off]
  · simp

private theorem ownForward_read {N : Type}
    (scale : ℂ) (J : Matrix (C × C) N ℂ) (a b : N) (x y : C) :
    passageBlock (checkerboardCurrentOppositePassage scale J)ᴴ b a y x =
      (star scale * scale) * J (y,x) a * star (J (y,x) b) := by
  change star (checkerboardCurrentOppositePassage scale J (a,x) (y,b)) = _
  rw [ownBack_read]
  simp only [star_mul,star_star]
  ring

/-- The same numbered row and column charts of the inverse
current produce the mate for the bilinear trace. -/
theorem ownPassage_traceMate
    (scale : ℂ) (J : Matrix (C × C) A ℂ) (K : Matrix (C × C) M ℂ) (S : Matrix M A ℂ)
    (left : K.map (starRingEnd ℂ) * S = J.submatrix Prod.swap id)
    (right : J.map (starRingEnd ℂ) * S.transpose = K.submatrix Prod.swap id)
    (m : M) (a : A) :
    (∑ n : M, S n a • passageBlock (checkerboardCurrentOppositePassage scale K)ᴴ n m) =
      ∑ b : A, S m b • returningBlock (checkerboardCurrentOppositePassage scale J) b a := by
  ext y x
  have leftRead : (∑ n : M, star (K (y,x) n) * S n a) = J (x,y) a :=
    congrArg (fun L : Matrix (C × C) A ℂ => L (y,x) a) left
  have rightRead : (∑ b : A, star (J (x,y) b) * S m b) = K (y,x) m :=
    congrArg (fun L : Matrix (C × C) M ℂ => L (x,y) m) right
  let u : ℂ := star scale * scale
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,ownForward_read,
    returningBlock,ownBack_read]
  calc
    _ = u * K (y,x) m * ∑ n : M, star (K (y,x) n) * S n a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      change S n a * (u * K (y,x) m * star (K (y,x) n)) =
        u * K (y,x) m * (star (K (y,x) n) * S n a)
      ring
    _ = u * (∑ b : A, star (J (x,y) b) * S m b) * J (x,y) a := by rw [leftRead,rightRead]
    _ = _ := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      change u * (star (J (x,y) b) * S m b) * J (x,y) a =
        S m b * (u * (star (J (x,y) b) * J (x,y) a))
      ring

end SymPlGH.NativeOwner
