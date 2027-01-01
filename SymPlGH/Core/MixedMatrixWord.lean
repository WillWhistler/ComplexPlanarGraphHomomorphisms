module

public import SymPlGH.Core.Matrix.MatrixCablePassage

/-!
# Words of physical sites and code factors

The coordinates retain the order and parenthesization of the
physical and code factors. Associators and unitors are the
coordinate maps of the original ordered factors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Matrix Kronecker

/-- The two generating objects and their tensor words. -/
inductive MixedMatrixWord where
  | empty
  | site
  | code
  | tensor (left right : MixedMatrixWord)
  deriving DecidableEq

namespace MixedMatrixWord

/-- The finite basis at each ordered cut. -/
def Index (V A : Type) : MixedMatrixWord → Type
  | .empty => Unit
  | .site => V
  | .code => A
  | .tensor X Y => Index V A X × Index V A Y

/-- The indices of a mixed matrix word are finite. -/
instance indexFintype (V A : Type) [Fintype V] [Fintype A] (W : MixedMatrixWord) :
    Fintype (Index V A W) :=
  match W with
  | .empty => inferInstanceAs (Fintype Unit)
  | .site => inferInstanceAs (Fintype V)
  | .code => inferInstanceAs (Fintype A)
  | .tensor X Y => by
    letI := indexFintype V A X
    letI := indexFintype V A Y
    exact inferInstanceAs (Fintype (Index V A X × Index V A Y))

/-- The indices of a mixed matrix word have decidable equality. -/
instance indexDecidableEq (V A : Type) [DecidableEq V] [DecidableEq A]
    (W : MixedMatrixWord) : DecidableEq (Index V A W) :=
  match W with
  | .empty => inferInstanceAs (DecidableEq Unit)
  | .site => inferInstanceAs (DecidableEq V)
  | .code => inferInstanceAs (DecidableEq A)
  | .tensor X Y => by
    letI := indexDecidableEq V A X
    letI := indexDecidableEq V A Y
    exact inferInstanceAs (DecidableEq (Index V A X × Index V A Y))

/-- Matrix read from the indicated input word to the output word. -/
abbrev WordMatrix (V A : Type) (X Y : MixedMatrixWord) :=
  Matrix (Index V A Y) (Index V A X) ℂ

end MixedMatrixWord

namespace OrderedCoordinateMatrix

variable {X Y Z W : Type*}

/-- The permutation matrix of a bijection of two finite bases. -/
def ofEquiv [DecidableEq Y] (e : X ≃ Y) : Matrix Y X ℂ :=
  Matrix.of fun y x => if y = e x then 1 else 0

/-- The permutation matrix of a bijection `e` has entry one where `y = e x` and zero elsewhere. -/
@[simp]
theorem ofEquiv_apply [DecidableEq Y] (e : X ≃ Y) (y : Y) (x : X) :
    ofEquiv e y x = if y = e x then 1 else 0 := rfl

/-- The adjoint of the permutation matrix of `e` is the permutation matrix of `e⁻¹`. -/
theorem ofEquiv_adj [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) :
    (ofEquiv e)ᴴ = ofEquiv e.symm := by
  ext x y
  rw [Matrix.conjTranspose_apply, ofEquiv_apply, ofEquiv_apply]
  split
  · rename_i eq
    rw [ite_eq_left (e.symm_apply_eq.mpr eq).symm, star_one]
  · rename_i ne
    rw [ite_eq_right (fun eq => ne (e.symm_apply_eq.mp eq.symm)), star_zero]

/-- The permutation matrix of the identity is the identity matrix. -/
theorem ofEquiv_refl [DecidableEq X] :
    ofEquiv (Equiv.refl X) = (1 : Matrix X X ℂ) := by
  ext x y
  rw [ofEquiv_apply, Equiv.refl_apply, Matrix.one_apply]

/-- Reading a permutation after a matrix reindexes its rows. -/
theorem ofEquiv_mul [Fintype X] [DecidableEq Y] (e : X ≃ Y) (M : Matrix X Z ℂ) :
    ofEquiv e * M = M.submatrix e.symm id := by
  ext y z
  rw [Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_eq_single (e.symm y)]
  · rw [ofEquiv_apply, e.apply_symm_apply, ite_eq_left rfl, one_mul]
    rfl
  · intro a _ off
    rw [ofEquiv_apply, ite_eq_right (fun eq => off (e.symm_apply_eq.mpr eq).symm), zero_mul]
  · simp

/-- Reading a permutation before a matrix reindexes its columns. -/
theorem mul_ofEquiv [Fintype Y] [DecidableEq Y] (M : Matrix Z Y ℂ) (e : X ≃ Y) :
    M * ofEquiv e = M.submatrix id e := by
  ext z x
  rw [Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_eq_single (e x)]
  · rw [ofEquiv_apply, ite_eq_left rfl, mul_one]
    rfl
  · intro a _ off
    rw [ofEquiv_apply, ite_eq_right off, mul_zero]
  · simp

/-- Permutation matrices compose along composite bijections. -/
theorem ofEquiv_trans [Fintype Y] [DecidableEq Y] [DecidableEq Z] (e : X ≃ Y) (f : Y ≃ Z) :
    ofEquiv f * ofEquiv e = ofEquiv (e.trans f) := by
  rw [mul_ofEquiv]
  rfl

/-- The Kronecker product of two permutation matrices is the permutation matrix of the product
    bijection. -/
theorem ofEquiv_prod [DecidableEq Y] [DecidableEq W] (e : X ≃ Y) (f : Z ≃ W) :
    ofEquiv e ⊗ₖ ofEquiv f = ofEquiv (e.prodCongr f) := by
  ext ⟨x,y⟩ ⟨u,v⟩
  change (if x = e u then (1:ℂ) else 0) * (if y = f v then 1 else 0) =
    if (x,y) = (e u, f v) then 1 else 0
  by_cases a : x = e u <;> by_cases b : y = f v <;> simp [a,b]

end OrderedCoordinateMatrix
end SymPlGH
