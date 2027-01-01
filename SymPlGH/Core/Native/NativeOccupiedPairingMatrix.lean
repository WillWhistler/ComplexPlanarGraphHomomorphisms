module

public import SymPlGH.Core.MixedMatrixWord

/-!
# Matrix reads of the two snake identities on occupied cuts
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open Matrix OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {A M : Type} [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M]

/-- A matrix read as one row indexed by pairs. -/
def pairingRow (S : Matrix M A ℂ) : Matrix Unit (M × A) ℂ :=
  fun _ atCut => S atCut.1 atCut.2

/-- A matrix read as one column indexed by pairs. -/
def copairingColumn (T : Matrix A M ℂ) : Matrix (A × M) Unit ℂ :=
  fun atCut _ => T atCut.1 atCut.2

/-- The pairing matrix satisfies the right snake identity. -/
theorem pairingMatrix_rightSnake (S : Matrix M A ℂ) (T : Matrix A M ℂ) (right : S * T = 1) :
    (pairingRow S ⊗ₖ (1 : Matrix M M ℂ)) * ofEquiv (Equiv.prodAssoc M A M).symm *
        ((1 : Matrix M M ℂ) ⊗ₖ copairingColumn T) =
      ofEquiv ((Equiv.prodUnique M Unit).trans (Equiv.uniqueProd M Unit).symm) := by
  rw [mul_ofEquiv]
  ext ⟨⟨⟩,m⟩ ⟨n,⟨⟩⟩
  change (∑ x : M × (A × M), (S x.1 x.2.1 * (1 : Matrix M M ℂ) m x.2.2) *
    ((1 : Matrix M M ℂ) x.1 n * T x.2.1 x.2.2)) =
    ofEquiv ((Equiv.prodUnique M Unit).trans (Equiv.uniqueProd M Unit).symm) ((),m) (n,())
  have last (p : M) (a : A) :
      (∑ q : M, (S p a * (1 : Matrix M M ℂ) m q) *
        ((1 : Matrix M M ℂ) p n * T a q)) = S p a * ((1 : Matrix M M ℂ) p n * T a m) := by
    rw [Finset.sum_eq_single m]
    · rw [Matrix.one_apply_eq,mul_one]
    · intro q _ off
      rw [Matrix.one_apply_ne off.symm,mul_zero,zero_mul]
    · simp
  simp only [Fintype.sum_prod_type,last]
  rw [Finset.sum_eq_single n]
  · simp only [Matrix.one_apply_eq,one_mul]
    have read := congrArg (fun matrix : Matrix M M ℂ => matrix n m) right
    change (∑ a : A, S n a * T a m) = _ at read
    rw [read]
    simp [ofEquiv_apply,Equiv.prodUnique,Equiv.uniqueProd,Matrix.one_apply,eq_comm]
  · intro p _ off
    simp only [Matrix.one_apply_ne off,zero_mul,mul_zero,Finset.sum_const_zero]
  · simp

/-- The pairing matrix satisfies the left snake identity. -/
theorem pairingMatrix_leftSnake (S : Matrix M A ℂ) (T : Matrix A M ℂ) (left : T * S = 1) :
    ((1 : Matrix A A ℂ) ⊗ₖ pairingRow S) * ofEquiv (Equiv.prodAssoc A M A) *
        (copairingColumn T ⊗ₖ (1 : Matrix A A ℂ)) =
      ofEquiv ((Equiv.uniqueProd A Unit).trans (Equiv.prodUnique A Unit).symm) := by
  rw [mul_ofEquiv]
  ext ⟨a,⟨⟩⟩ ⟨⟨⟩,b⟩
  change (∑ x : (A × M) × A, ((1 : Matrix A A ℂ) a x.1.1 * S x.1.2 x.2) *
    (T x.1.1 x.1.2 * (1 : Matrix A A ℂ) x.2 b)) =
    ofEquiv ((Equiv.uniqueProd A Unit).trans (Equiv.prodUnique A Unit).symm) (a,()) ((),b)
  have last (p : A) (m : M) :
      (∑ q : A, ((1 : Matrix A A ℂ) a p * S m q) *
        (T p m * (1 : Matrix A A ℂ) q b)) = ((1 : Matrix A A ℂ) a p * S m b) * T p m := by
    rw [Finset.sum_eq_single b]
    · rw [Matrix.one_apply_eq,mul_one]
    · intro q _ off
      rw [Matrix.one_apply_ne off,mul_zero,mul_zero]
    · simp
  simp only [Fintype.sum_prod_type,last]
  rw [Finset.sum_eq_single a]
  · have read := congrArg (fun matrix : Matrix A A ℂ => matrix a b) left
    change (∑ m : M, T a m * S m b) = _ at read
    simp only [Matrix.one_apply_eq,one_mul]
    calc
      _ = ∑ m : M, T a m * S m b := Finset.sum_congr rfl (fun m _ => mul_comm (S m b) (T a m))
      _ = _ := read.trans (by simp [ofEquiv_apply,Equiv.prodUnique,Equiv.uniqueProd,Matrix.one_apply])
  · intro p _ off
    simp only [Matrix.one_apply_ne off.symm,zero_mul,Finset.sum_const_zero]
  · simp

end SymPlGH.NativeOwner
