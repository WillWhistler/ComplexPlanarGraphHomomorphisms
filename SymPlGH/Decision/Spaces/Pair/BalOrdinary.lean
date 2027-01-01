module

public import SymPlGH.Decision.Spaces.Pair.BalFlat

/-!
# The balanced word category over the complex numbers

Section 43, the case `K = ℂ`. Over the reference `ℂ` with its trivial
Frobenius normalization (`refFrobeniusC`) every bimodule has scalar actions, the balancing
projections are identities (`bP_C`), every matrix between the Kronecker coordinates of two words
is the flat reading of a unique map (`bflatEquivC`), and the flat reading turns tensor products
into Kronecker products (`bflat_tensor_C`), the associator into the permutation of the coordinates
(`bflat_associator_C`) and the unitors into the removal of the coordinate of the unit
(`bflat_leftUnitor_C`, `bflat_rightUnitor_C`): the checks of the balanced word category are those
of the matrices on words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat OrderedCoordinateMatrix
open scoped Kronecker

/-- **The trivial Frobenius normalization of the complex numbers**: one basis element `1`. -/
def refFrobeniusC : RefFrobenius ℂ where
  k := 1
  b := fun _ => 1
  τ := LinearMap.id
  trace_comm x y := mul_comm x y
  trace_star _ := rfl
  sa _ := star_one ℂ
  orthonormal i j := by simp [Subsingleton.elim i j]
  expand a := by simp
  sum_sq := by simp

/-- The basis of the reference `ℂ` is `1`. -/
@[simp] theorem refFrobeniusC_b (i : Fin refFrobeniusC.k) : refFrobeniusC.b i = 1 := rfl

/-- The trivial bimodule over the complex numbers on `Fin n`. -/
def trivRef (n : ℕ) : RefBimodule ℂ where
  ι := Fin n
  left := Algebra.ofId ℂ _
  right := (Algebra.ofId ℂ _).comp (AlgEquiv.toOpposite ℂ ℂ).symm.toAlgHom
  left_star a := by
    simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, conjTranspose_smul]
  right_star a := by
    simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, conjTranspose_smul]
  commute a b := by
    simp only [AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
    exact smul_comm _ _ _

/-- The trivial bimodule over the complex numbers on `Fin n`, as an object. -/
def trivBim (n : ℕ) : BimCat refFrobeniusC := ⟨trivRef n⟩

/-- Over the reference `ℂ`, the left action of `a` is scalar multiplication. -/
theorem left_C (M : BimCat refFrobeniusC) (a : ℂ) : M.bim.left a = a • 1 := by
  rw [show a = a • (1 : ℂ) by simp, map_smul, map_one, smul_one_smul]

/-- Over the reference `ℂ`, the right action of `b` is scalar multiplication. -/
theorem right_C (M : BimCat refFrobeniusC) (b : ℂᵐᵒᵖ) : M.bim.right b = (unop b) • 1 := by
  rw [show b = (unop b) • (1 : ℂᵐᵒᵖ) from by
      apply MulOpposite.unop_injective; simp, map_smul, map_one]
  simp

/-- Over the complex numbers the left action of a tree is scalar multiplication. -/
theorem treeL_C : ∀ (w : BimTree refFrobeniusC) (a : ℂ), BimTree.L w a = a • 1
  | .leaf M, a => left_C M a
  | .node u _, a => by
    simp only [BimTree.L]
    rw [treeL_C u a, smul_kronecker, one_kronecker_one]

/-- Over the complex numbers the right action of a tree is scalar multiplication. -/
theorem treeR_C : ∀ (w : BimTree refFrobeniusC) (b : ℂᵐᵒᵖ), BimTree.R w b = (unop b) • 1
  | .leaf M, b => right_C M b
  | .node _ v, b => by
    simp only [BimTree.R]
    rw [treeR_C v b, kronecker_smul, one_kronecker_one]

/-- Over the complex numbers the balancing projection of a tree is the identity. -/
theorem treeP_C : ∀ w : BimTree refFrobeniusC, BimTree.P w = 1
  | .leaf _ => rfl
  | .node u v => by
    simp only [BimTree.P, treeP_C u, treeP_C v, treeL_C, treeR_C, Matrix.mul_one, refFrobeniusC_b,
      unop_op, one_smul, one_kronecker_one]
    change ∑ _x : Fin 1, (1 : Matrix (BimTree.Ix u × BimTree.Ix v) (BimTree.Ix u × BimTree.Ix v) ℂ) = 1
    simp

namespace BalObj

variable {L : Type} {A : L → BimCat refFrobeniusC}

/-- **Over the complex numbers the balancing projections are identities.** -/
theorem bP_C (W : Word L) : bP A W = 1 := treeP_C _

/-- **Over the complex numbers every matrix is the flat reading of a map.** -/
theorem exists_bflat_C {X Y : BalObj A} (M : Matrix (balIx A Y.word) (balIx A X.word) ℂ) :
    ∃ f : X ⟶ Y, bflat f = M := by
  refine (exists_bflat_iff M).2 ⟨by rw [bP_C, bP_C, Matrix.one_mul, Matrix.mul_one],
    fun a => ?_, fun b => ?_⟩
  · simp only [bL, treeL_C, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · simp only [bR, treeR_C, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- The flat reading over the complex numbers as a linear equivalence onto all matrices. -/
def bflatEquivC (X Y : BalObj A) : (X ⟶ Y) ≃ₗ[ℂ] Matrix (balIx A Y.word) (balIx A X.word) ℂ :=
  LinearEquiv.ofBijective
    { toFun := bflat
      map_add' := fun f g => by
        change bQ Y * (mat (hom f) + mat (hom g)) * (bQ X)ᴴ = _
        rw [Matrix.mul_add, Matrix.add_mul]; rfl
      map_smul' := fun c f => by
        change bQ Y * (c • mat (hom f)) * (bQ X)ᴴ = _
        rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    ⟨bflat_injective, fun M => exists_bflat_C M⟩

/-- Over the reference `ℂ`, the flat reading of a tensor of maps is the Kronecker product. -/
theorem bflat_tensor_C {X Y X' Y' : BalObj A} (f : X ⟶ Y) (g : X' ⟶ Y') :
    bflat (f ⊗ₘ g) = bflat f ⊗ₖ bflat g := by
  rw [bflat_tensor, bP_C, Matrix.one_mul]

/-- Over the reference `ℂ`, the flat reading of the associator is the permutation matrix of the
    product associator. -/
theorem bflat_associator_C (X Y Z : BalObj A) :
    bflat (α_ X Y Z).hom =
      ofEquiv (Equiv.prodAssoc (balIx A X.word) (balIx A Y.word) (balIx A Z.word)) := by
  rw [bflat_associator, bP_C, Matrix.mul_one]

/-- Over the reference `ℂ`, the flat reading of the left unitor is a permutation matrix. -/
theorem bflat_leftUnitor_C (X : BalObj A) :
    bflat (λ_ X).hom = ofEquiv (Equiv.uniqueProd (balIx A X.word) (Fin 1)) := by
  rw [bflat_leftUnitor, bP_C, Matrix.mul_one]
  ext m ⟨i, p⟩
  rw [bActL_apply, bP_C, Matrix.mul_one, bL, treeL_C]
  change ((1 : ℂ) • (1 : Matrix (balIx A X.word) (balIx A X.word) ℂ)) m p = _
  rw [one_smul]
  simp only [ofEquiv, Matrix.one_apply]
  rfl

/-- Over the reference `ℂ`, the flat reading of the right unitor is a permutation matrix. -/
theorem bflat_rightUnitor_C (X : BalObj A) :
    bflat (ρ_ X).hom = ofEquiv (Equiv.prodUnique (balIx A X.word) (Fin 1)) := by
  rw [bflat_rightUnitor, bP_C, Matrix.mul_one]
  ext m ⟨p, i⟩
  rw [bActR_apply, bP_C, Matrix.mul_one, bR, treeR_C]
  change ((1 : ℂ) • (1 : Matrix (balIx A X.word) (balIx A X.word) ℂ)) m p = _
  rw [one_smul]
  simp only [ofEquiv, Matrix.one_apply]
  rfl

end BalObj

end SymPlGH.Decision.Spaces.Pair
