module

public import SymPlGH.Evaluation.Frames.Point
public import SymPlGH.Core.MixedMatrixWord

/-!
# A copyable orthonormal basis

See Lemma 17.6: in coordinates `μ_K(e_a ⊗ e_b) = [a = b] e_a` and `η_K = Σ_a e_a`, so `K` is special dagger
Frobenius. For an isometry `U : ℂ^ι → V` (an
orthonormal family `e_a = U e_a`), the product `μ = U Δ† (U† ⊗ U†)`, the unit `U η` and the
projection `U U†` satisfy the laws of a commutative special dagger Frobenius algebra on the range of
`U`, and the image of a basis point is copied with counit one. Everything reduces to the laws of the
coordinate COPY `Δ` on `ι`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Structural

open Matrix SymPlGH.Evaluation.Frames OrderedCoordinateMatrix
open scoped Kronecker

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- COPY coassociativity: `(Δ ⊗ 1) Δ = α⁻¹ (1 ⊗ Δ) Δ`, in the product form. -/
theorem copy_coassoc :
    ((copyMatrix ι)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) *
        ofEquiv (Equiv.prodAssoc ι ι ι).symm * ((1 : Matrix ι ι ℂ) ⊗ₖ copyMatrix ι) =
      copyMatrix ι * (copyMatrix ι)ᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply,
    copyMatrix, ofEquiv_apply, Matrix.one_apply, Equiv.prodAssoc_symm_apply, Prod.mk.injEq,
    apply_ite star, star_one, star_zero]
  by_cases h1 : i = j <;> by_cases h2 : j = k <;> by_cases h3 : k = l <;>
    simp [h1, h2, h3, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] <;> grind

/-- COPY associativity: `μ (μ ⊗ 1) = μ (1 ⊗ μ) α`. -/
theorem copy_assoc :
    (copyMatrix ι)ᴴ * ((copyMatrix ι)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) =
      (copyMatrix ι)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ (copyMatrix ι)ᴴ) * ofEquiv (Equiv.prodAssoc ι ι ι) := by
  ext i ⟨⟨j, k⟩, l⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply,
    copyMatrix, ofEquiv_apply, Matrix.one_apply, Equiv.prodAssoc_apply, Prod.mk.injEq,
    apply_ite star, star_one, star_zero]
  by_cases h1 : i = j <;> by_cases h2 : j = k <;> by_cases h3 : k = l <;>
    simp [h1, h2, h3, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] <;> grind

/-- Naturality of the associator for Kronecker products. -/
theorem kron_assoc_natural {α β γ α' β' γ' : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype α'] [Fintype β'] [Fintype γ']
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ']
    (A : Matrix α α' ℂ) (B : Matrix β β' ℂ) (C : Matrix γ γ' ℂ) :
    (A ⊗ₖ (B ⊗ₖ C)) * ofEquiv (Equiv.prodAssoc α' β' γ') =
      ofEquiv (Equiv.prodAssoc α β γ) * ((A ⊗ₖ B) ⊗ₖ C) := by
  rw [mul_ofEquiv, ofEquiv_mul]
  ext ⟨a, b, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp [kroneckerMap_apply, mul_assoc]

/-- Naturality of the left unitor. -/
theorem unitL_natural {α α' : Type} [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    (A : Matrix α α' ℂ) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ A) * ofEquiv (Equiv.uniqueProd α' Unit).symm =
      ofEquiv (Equiv.uniqueProd α Unit).symm * A := by
  rw [mul_ofEquiv, ofEquiv_mul]
  ext ⟨u, a⟩ a'
  simp [kroneckerMap_apply]

/-- Naturality of the right unitor. -/
theorem unitR_natural {α α' : Type} [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    (A : Matrix α α' ℂ) :
    (A ⊗ₖ (1 : Matrix Unit Unit ℂ)) * ofEquiv (Equiv.prodUnique α' Unit).symm =
      ofEquiv (Equiv.prodUnique α Unit).symm * A := by
  rw [mul_ofEquiv, ofEquiv_mul]
  ext ⟨a, u⟩ a'
  simp [kroneckerMap_apply]

/-- Naturality of the flip. -/
theorem flip_natural {α α' : Type} [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    (A B : Matrix α α' ℂ) :
    (A ⊗ₖ B) * ofEquiv (Equiv.prodComm α' α') = ofEquiv (Equiv.prodComm α α) * (B ⊗ₖ A) := by
  rw [mul_ofEquiv, ofEquiv_mul]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [kroneckerMap_apply, mul_comm]

/-- The unit of COPY, left: `μ (η ⊗ 1) = λ`. -/
theorem copy_unit_left :
    (copyMatrix ι)ᴴ * (Matrix.of (fun (_ : ι) (_ : Unit) => (1 : ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ)) =
      ofEquiv (Equiv.uniqueProd ι Unit) := by
  ext i ⟨u, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply, copyMatrix,
    ofEquiv_apply, Matrix.one_apply, apply_ite star, star_one, star_zero, Matrix.of_apply,
    Equiv.uniqueProd_apply]
  by_cases h : i = j
  · subst h; simp [ite_and, Finset.sum_ite_eq']
  · simp [h, Ne.symm h, ite_and, Finset.sum_ite_eq']

/-- The unit of COPY, right: `μ (1 ⊗ η) = ρ`. -/
theorem copy_unit_right :
    (copyMatrix ι)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.of (fun (_ : ι) (_ : Unit) => (1 : ℂ))) =
      ofEquiv (Equiv.prodUnique ι Unit) := by
  ext i ⟨j, u⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply, copyMatrix,
    ofEquiv_apply, Matrix.one_apply, apply_ite star, star_one, star_zero, Matrix.of_apply,
    Equiv.prodUnique_apply]
  by_cases h : i = j
  · subst h; simp [ite_and, Finset.sum_ite_eq']
  · simp [h, Ne.symm h, ite_and, Finset.sum_ite_eq']

/-- COPY is commutative for the literal flip. -/
theorem copy_comm : (copyMatrix ι)ᴴ * ofEquiv (Equiv.prodComm ι ι) = (copyMatrix ι)ᴴ := by
  rw [mul_ofEquiv]
  ext i ⟨j, k⟩
  simp only [submatrix_apply, id, conjTranspose_apply, copyMatrix, Equiv.prodComm_apply,
    Prod.fst_swap, Prod.snd_swap]
  by_cases h1 : j = i <;> by_cases h2 : k = i <;> simp [h1, h2]

/-- A basis point is copied: `Δ e_p = e_p ⊗ e_p`. -/
theorem copy_point (p : ι) :
    copyMatrix ι * Matrix.of (fun (i : ι) (_ : Unit) => if i = p then (1 : ℂ) else 0) =
      (Matrix.of (fun (i : ι) (_ : Unit) => if i = p then (1 : ℂ) else 0) ⊗ₖ
        Matrix.of (fun (i : ι) (_ : Unit) => if i = p then (1 : ℂ) else 0)) *
        ofEquiv (Equiv.prodUnique Unit Unit).symm := by
  rw [mul_ofEquiv]
  ext ⟨i, j⟩ u
  simp only [Matrix.mul_apply, copyMatrix, Matrix.of_apply, submatrix_apply, id, kroneckerMap_apply]
  by_cases h1 : i = p <;> by_cases h2 : j = p <;> simp [h1, h2, ite_and]

variable (U : Matrix V ι ℂ)

/-- The product `μ = U Δ† (U† ⊗ U†)` of the copyable basis. -/
def basisMul : Matrix V (V × V) ℂ := U * (copyMatrix ι)ᴴ * (Uᴴ ⊗ₖ Uᴴ)

/-- The unit `U η`. -/
def basisUnit : Matrix V Unit ℂ := U * Matrix.of (fun (_ : ι) (_ : Unit) => (1 : ℂ))

/-- The basis point `U e_p`. -/
def basisPoint (p : ι) : Matrix V Unit ℂ :=
  U * Matrix.of (fun (i : ι) (_ : Unit) => if i = p then (1 : ℂ) else 0)

variable {U} (iso : Uᴴ * U = 1)
include iso

omit [DecidableEq V] [Fintype ι] in
/-- The tensor square of an isometry is an isometry. -/
theorem basis_kron_iso : (Uᴴ ⊗ₖ Uᴴ) * (U ⊗ₖ U) = 1 := by
  rw [← mul_kronecker_mul, iso, one_kronecker_one]

/-- The basis multiplication is supported on the range of `U`. -/
theorem basisMul_support : U * Uᴴ * basisMul U * ((U * Uᴴ) ⊗ₖ (U * Uᴴ)) = basisMul U := by
  simp only [basisMul]
  rw [mul_kronecker_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Uᴴ ⊗ₖ Uᴴ), basis_kron_iso iso, Matrix.one_mul,
    ← Matrix.mul_assoc Uᴴ U, iso, Matrix.one_mul]

/-- The basis multiplication is special. -/
theorem basisMul_special : basisMul U * (basisMul U)ᴴ = U * Uᴴ := by
  simp only [basisMul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Uᴴ ⊗ₖ Uᴴ), basis_kron_iso iso, Matrix.one_mul,
    ← Matrix.mul_assoc (copyMatrix ι)ᴴ, copyMatrix_isometry, Matrix.one_mul]

/-- The adjoint isometry after the basis multiplication. -/
theorem adj_basisMul : Uᴴ * basisMul U = (copyMatrix ι)ᴴ * (Uᴴ ⊗ₖ Uᴴ) := by
  simp only [basisMul, ← Matrix.mul_assoc, iso, Matrix.one_mul]

/-- The adjoint isometry absorbs the range projection. -/
theorem adj_proj : Uᴴ * (U * Uᴴ) = (1 : Matrix ι ι ℂ) * Uᴴ := by rw [← Matrix.mul_assoc, iso]

/-- The basis multiplication is associative. -/
theorem basisMul_assoc :
    basisMul U * (basisMul U ⊗ₖ (U * Uᴴ)) =
      basisMul U * ((U * Uᴴ) ⊗ₖ basisMul U) * ofEquiv (Equiv.prodAssoc V V V) := by
  have hL : (Uᴴ ⊗ₖ Uᴴ) * (basisMul U ⊗ₖ (U * Uᴴ)) =
      ((copyMatrix ι)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) * ((Uᴴ ⊗ₖ Uᴴ) ⊗ₖ Uᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, adj_basisMul iso, adj_proj iso]
  have hR : (Uᴴ ⊗ₖ Uᴴ) * ((U * Uᴴ) ⊗ₖ basisMul U) =
      ((1 : Matrix ι ι ℂ) ⊗ₖ (copyMatrix ι)ᴴ) * (Uᴴ ⊗ₖ (Uᴴ ⊗ₖ Uᴴ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, adj_basisMul iso, adj_proj iso]
  calc basisMul U * (basisMul U ⊗ₖ (U * Uᴴ))
      = U * (copyMatrix ι)ᴴ * ((Uᴴ ⊗ₖ Uᴴ) * (basisMul U ⊗ₖ (U * Uᴴ))) := by
        simp only [basisMul, Matrix.mul_assoc]
    _ = U * ((copyMatrix ι)ᴴ * ((copyMatrix ι)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ))) * ((Uᴴ ⊗ₖ Uᴴ) ⊗ₖ Uᴴ) := by
        rw [hL]; simp only [Matrix.mul_assoc]
    _ = U * (copyMatrix ι)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ (copyMatrix ι)ᴴ) *
          (ofEquiv (Equiv.prodAssoc ι ι ι) * ((Uᴴ ⊗ₖ Uᴴ) ⊗ₖ Uᴴ)) := by
        rw [copy_assoc]; simp only [Matrix.mul_assoc]
    _ = U * (copyMatrix ι)ᴴ * (((1 : Matrix ι ι ℂ) ⊗ₖ (copyMatrix ι)ᴴ) * (Uᴴ ⊗ₖ (Uᴴ ⊗ₖ Uᴴ))) *
          ofEquiv (Equiv.prodAssoc V V V) := by
        rw [← kron_assoc_natural]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hR]; simp only [basisMul, Matrix.mul_assoc]

/-- The basis unit is a left unit. -/
theorem basisMul_unit_left :
    basisMul U * (basisUnit U ⊗ₖ (U * Uᴴ)) * ofEquiv (Equiv.uniqueProd V Unit).symm = U * Uᴴ := by
  have h : (Uᴴ ⊗ₖ Uᴴ) * (basisUnit U ⊗ₖ (U * Uᴴ)) =
      (Matrix.of (fun (_ : ι) (_ : Unit) => (1 : ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ)) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ Uᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, adj_proj iso, basisUnit, ← Matrix.mul_assoc, iso]
    simp only [Matrix.one_mul, Matrix.mul_one]
  calc basisMul U * (basisUnit U ⊗ₖ (U * Uᴴ)) * ofEquiv (Equiv.uniqueProd V Unit).symm
      = U * ((copyMatrix ι)ᴴ * (Matrix.of (fun (_ : ι) (_ : Unit) => (1 : ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ))) *
          (((1 : Matrix Unit Unit ℂ) ⊗ₖ Uᴴ) * ofEquiv (Equiv.uniqueProd V Unit).symm) := by
        simp only [basisMul, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (Uᴴ ⊗ₖ Uᴴ), h]
        simp only [Matrix.mul_assoc]
    _ = U * Uᴴ := by
        rw [copy_unit_left, unitL_natural, ← Matrix.mul_assoc, Matrix.mul_assoc U, ofEquiv_trans,
          Equiv.symm_trans_self, ofEquiv_refl, Matrix.mul_one]

/-- The basis unit is a right unit. -/
theorem basisMul_unit_right :
    basisMul U * ((U * Uᴴ) ⊗ₖ basisUnit U) * ofEquiv (Equiv.prodUnique V Unit).symm = U * Uᴴ := by
  have h : (Uᴴ ⊗ₖ Uᴴ) * ((U * Uᴴ) ⊗ₖ basisUnit U) =
      ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.of (fun (_ : ι) (_ : Unit) => (1 : ℂ))) *
        (Uᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, adj_proj iso, basisUnit, ← Matrix.mul_assoc, iso]
    simp only [Matrix.one_mul, Matrix.mul_one]
  calc basisMul U * ((U * Uᴴ) ⊗ₖ basisUnit U) * ofEquiv (Equiv.prodUnique V Unit).symm
      = U * ((copyMatrix ι)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.of (fun (_ : ι) (_ : Unit) => (1 : ℂ)))) *
          ((Uᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ)) * ofEquiv (Equiv.prodUnique V Unit).symm) := by
        simp only [basisMul, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (Uᴴ ⊗ₖ Uᴴ), h]
        simp only [Matrix.mul_assoc]
    _ = U * Uᴴ := by
        rw [copy_unit_right, unitR_natural, ← Matrix.mul_assoc, Matrix.mul_assoc U, ofEquiv_trans,
          Equiv.symm_trans_self, ofEquiv_refl, Matrix.mul_one]

omit iso in
/-- The basis multiplication is commutative. -/
theorem basisMul_comm : basisMul U * ofEquiv (Equiv.prodComm V V) = basisMul U := by
  rw [basisMul, Matrix.mul_assoc, flip_natural, ← Matrix.mul_assoc, Matrix.mul_assoc U, copy_comm]

/-- The basis multiplication satisfies the Frobenius relation. -/
theorem basisMul_frobenius :
    (basisMul U ⊗ₖ (U * Uᴴ)) * ofEquiv (Equiv.prodAssoc V V V).symm * ((U * Uᴴ) ⊗ₖ (basisMul U)ᴴ) =
      (basisMul U)ᴴ * basisMul U := by
  have left : basisMul U ⊗ₖ (U * Uᴴ) =
      (U ⊗ₖ U) * (((copyMatrix ι)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) * ((Uᴴ ⊗ₖ Uᴴ) ⊗ₖ Uᴴ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, basisMul, Matrix.one_mul, Matrix.mul_assoc]
  have right : (U * Uᴴ) ⊗ₖ (basisMul U)ᴴ =
      ((U ⊗ₖ (U ⊗ₖ U)) * ((1 : Matrix ι ι ℂ) ⊗ₖ copyMatrix ι)) * (Uᴴ ⊗ₖ Uᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, basisMul, Matrix.mul_one]
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have middle : ((Uᴴ ⊗ₖ Uᴴ) ⊗ₖ Uᴴ) * ofEquiv (Equiv.prodAssoc V V V).symm * (U ⊗ₖ (U ⊗ₖ U)) =
      ofEquiv (Equiv.prodAssoc ι ι ι).symm := by
    rw [mul_ofEquiv]
    have : ((Uᴴ ⊗ₖ Uᴴ) ⊗ₖ Uᴴ).submatrix id (Equiv.prodAssoc V V V).symm * (U ⊗ₖ (U ⊗ₖ U)) =
        ((Uᴴ ⊗ₖ (Uᴴ ⊗ₖ Uᴴ)) * (U ⊗ₖ (U ⊗ₖ U))).submatrix (Equiv.prodAssoc ι ι ι) id := by
      ext ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩
      simp only [Matrix.mul_apply, submatrix_apply, id, kroneckerMap_apply, Fintype.sum_prod_type,
        Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    rw [this, ← mul_kronecker_mul, ← mul_kronecker_mul, iso, one_kronecker_one, one_kronecker_one]
    ext ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩
    simp only [submatrix_apply, id, Matrix.one_apply, ofEquiv_apply, Equiv.prodAssoc_apply,
      Equiv.prodAssoc_symm_apply, Prod.mk.injEq]
    by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : c = c' <;> simp [h1, h2, h3]
  calc (basisMul U ⊗ₖ (U * Uᴴ)) * ofEquiv (Equiv.prodAssoc V V V).symm *
          ((U * Uᴴ) ⊗ₖ (basisMul U)ᴴ)
      = (U ⊗ₖ U) * ((copyMatrix ι)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) *
          (((Uᴴ ⊗ₖ Uᴴ) ⊗ₖ Uᴴ) * ofEquiv (Equiv.prodAssoc V V V).symm * (U ⊗ₖ (U ⊗ₖ U))) *
          ((1 : Matrix ι ι ℂ) ⊗ₖ copyMatrix ι) * (Uᴴ ⊗ₖ Uᴴ) := by
        rw [left, right]; simp only [Matrix.mul_assoc]
    _ = (U ⊗ₖ U) * (((copyMatrix ι)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) * ofEquiv (Equiv.prodAssoc ι ι ι).symm *
          ((1 : Matrix ι ι ℂ) ⊗ₖ copyMatrix ι)) * (Uᴴ ⊗ₖ Uᴴ) := by
        rw [middle]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [copy_coassoc, basisMul]
        simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose,
          Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, iso, Matrix.one_mul]

omit [DecidableEq V] in
/-- The adjoint basis multiplication copies each basis point. -/
theorem basisPoint_copy (p : ι) :
    (basisMul U)ᴴ * basisPoint U p =
      (basisPoint U p ⊗ₖ basisPoint U p) * ofEquiv (Equiv.prodUnique Unit Unit).symm := by
  simp only [basisMul, basisPoint, conjTranspose_mul, conjTranspose_kronecker,
    conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, iso, Matrix.one_mul, copy_point, ← Matrix.mul_assoc,
    mul_kronecker_mul]

omit [DecidableEq V] in
/-- The counit sends each basis point to `1`. -/
theorem basisPoint_counit (p : ι) : (basisUnit U)ᴴ * basisPoint U p = 1 := by
  simp only [basisUnit, basisPoint, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, iso, Matrix.one_mul]
  ext u v
  simp [Matrix.mul_apply, Finset.sum_ite_eq']

end SymPlGH.Evaluation.Structural
