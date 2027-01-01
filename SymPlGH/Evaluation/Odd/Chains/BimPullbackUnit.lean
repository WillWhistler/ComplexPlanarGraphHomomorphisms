module

public import SymPlGH.Evaluation.Odd.Chains.BimPullback

@[expose] public section

attribute [local simp] Function.swap

/-!
# The unit of a pullback of bimodules: an isometry onto a central summand

See Section 27. Let `π : K → K'` be a surjective unital star
homomorphism of references and `p` a central element of `K` with `π p = 1` and
`τ_K(a p) = τ_{K'}(π a)` for all `a` (`PullSupport`): `p` is the central support of `π`, and the
trace of `K` cut by `p` is the trace of `K'`. Then:

* `BimCat.pullCoord`: the coordinate change `T_(j i) = τ'(b'_j π(b_i))` from the basis of `K` to the
  basis of `K'`; it intertwines left and right multiplications through `π`
  (`pullCoord_leftMat`, `pullCoord_rightMat`), `Tᴴ T` is left multiplication by `p`
  (`pullCoord_adj_mul`) and `T Tᴴ = 1` (`pullCoord_mul_adj`, from a right inverse of `T` built from
  preimages of the basis of `K'`).
* `BimCat.pullUnit`: `Tᴴ` as a map from the pulled unit of `K'` to the unit of `K`, an isometry
  (`pullUnit_isometry`) with range projection left multiplication by `p` (`mat_pullUnit_range`).
* The unitors of the pulled bimodules are those of the original ones through `pullUnit` and the
  tensorators (`pull_leftUnitor`, `pull_rightUnitor`): the left action of `K` on a pulled bimodule,
  precomposed with `Tᴴ ⊗ 1`, is the left action of `K'` (`actL_pullCoord`), and likewise on the
  right (`actR_pullCoord`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite
open scoped Kronecker

variable {K K' : Type} [Ring K] [Algebra ℂ K] [StarRing K] [Ring K'] [Algebra ℂ K'] [StarRing K']

/-- **The central support of a star homomorphism of references**, cutting the trace of the source
to the trace of the target. -/
structure PullSupport (F : RefFrobenius K) (F' : RefFrobenius K') (π : K →⋆ₐ[ℂ] K') where
  p : K
  central : ∀ a, p * a = a * p
  map_p : π p = 1
  tau : ∀ a, F.τ (a * p) = F'.τ (π a)

namespace BimCat

variable {F : RefFrobenius K} {F' : RefFrobenius K'} {π : K →⋆ₐ[ℂ] K'}

variable (F F' π) in
/-- **The coordinate change through `π`**: `T_(j i) = τ'(b'_j π(b_i))`. -/
def pullCoord : Matrix (Fin F'.k) (Fin F.k) ℂ := Matrix.of fun j i => F'.τ (F'.b j * π (F.b i))

/-- The entry of the coordinate matrix of the star homomorphism `π` at `(j, i)` is `τ' (b' j * π (b
    i))`. -/
theorem pullCoord_apply (j : Fin F'.k) (i : Fin F.k) :
    pullCoord F F' π j i = F'.τ (F'.b j * π (F.b i)) := rfl

/-- Expanding `x` in the basis: `∑ i, τ' (y * π (b i)) * τ (b i * x) = τ' (y * π x)`. -/
theorem sum_pullCoord_tau (y : K') (x : K) :
    ∑ i, F'.τ (y * π (F.b i)) * F.τ (F.b i * x) = F'.τ (y * π x) := by
  conv_rhs => rw [← F.expand x]
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The coordinate change intertwines left multiplications.** -/
theorem pullCoord_leftMat (a : K) :
    pullCoord F F' π * F.leftMat a = F'.leftMat (π a) * pullCoord F F' π := by
  ext j k
  simp only [Matrix.mul_apply, pullCoord_apply]
  change ∑ i, F'.τ (F'.b j * π (F.b i)) * F.τ (F.b i * (a * F.b k)) =
    ∑ l, F'.τ (F'.b j * (π a * F'.b l)) * F'.τ (F'.b l * π (F.b k))
  rw [sum_pullCoord_tau]
  simp only [← mul_assoc]
  rw [F'.sum_tau_tau, map_mul π, ← mul_assoc]

/-- **The coordinate change intertwines right multiplications.** -/
theorem pullCoord_rightMat (a : K) :
    pullCoord F F' π * F.rightMat (op a) = F'.rightMat (op (π a)) * pullCoord F F' π := by
  ext j k
  simp only [Matrix.mul_apply, pullCoord_apply]
  change ∑ i, F'.τ (F'.b j * π (F.b i)) * F.τ (F.b i * (F.b k * a)) =
    ∑ l, F'.τ (F'.b j * (F'.b l * π a)) * F'.τ (F'.b l * π (F.b k))
  rw [sum_pullCoord_tau]
  have e : ∀ l, F'.τ (F'.b j * (F'.b l * π a)) = F'.τ ((π a * F'.b j) * F'.b l) := by
    intro l
    rw [← mul_assoc, F'.trace_comm, mul_assoc]
  simp only [e]
  rw [F'.sum_tau_tau, map_mul π, ← mul_assoc, F'.trace_comm, mul_assoc]

/-- `Tᴴ T` is left multiplication by the central support. -/
theorem pullCoord_adj_mul (P : PullSupport F F' π) :
    (pullCoord F F' π)ᴴ * pullCoord F F' π = F.leftMat P.p := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pullCoord_apply]
  rw [F'.parseval, ← map_star, F.sa, ← map_mul, ← P.tau]
  change _ = F.τ (F.b i * (P.p * F.b k))
  rw [P.central, mul_assoc]

variable (F F') in
/-- A right inverse of the coordinate change, from preimages of the basis of `K'`. -/
def pullCoordInv (hπ : Function.Surjective π) : Matrix (Fin F.k) (Fin F'.k) ℂ :=
  Matrix.of fun i j => F.τ (F.b i * Classical.choose (hπ (F'.b j)))

/-- For surjective `π`, the coordinate matrix of `π` has a right inverse. -/
theorem pullCoord_mul_inv (hπ : Function.Surjective π) :
    pullCoord F F' π * pullCoordInv F F' hπ = 1 := by
  ext j j'
  simp only [Matrix.mul_apply, pullCoord_apply, pullCoordInv, Matrix.of_apply]
  rw [sum_pullCoord_tau, Classical.choose_spec (hπ (F'.b j')), F'.orthonormal, Matrix.one_apply]

/-- `T Tᴴ = 1`. -/
theorem pullCoord_mul_adj (hπ : Function.Surjective π) (P : PullSupport F F' π) :
    pullCoord F F' π * (pullCoord F F' π)ᴴ = 1 := by
  calc pullCoord F F' π * (pullCoord F F' π)ᴴ
      = pullCoord F F' π * (pullCoord F F' π)ᴴ * (pullCoord F F' π * pullCoordInv F F' hπ) := by
        rw [pullCoord_mul_inv, Matrix.mul_one]
    _ = pullCoord F F' π * ((pullCoord F F' π)ᴴ * pullCoord F F' π) * pullCoordInv F F' hπ := by
        simp only [Matrix.mul_assoc]
    _ = F'.leftMat (π P.p) * pullCoord F F' π * pullCoordInv F F' hπ := by
        rw [pullCoord_adj_mul P, pullCoord_leftMat]
    _ = 1 := by rw [P.map_p, map_one, Matrix.one_mul, pullCoord_mul_inv]

/-- **The pulled unit of `K'` in the unit of `K`**: the adjoint coordinate change. -/
def pullUnit : pullObj (F := F) π (unitObj F') ⟶ unitObj F :=
  ⟨(pullCoord F F' π)ᴴ, fun a => by
      have h := congrArg conjTranspose (pullCoord_leftMat (F := F) (F' := F') (π := π) (star a))
      have e1 : F.leftMat (star a) = (F.leftMat a)ᴴ := F.regular.left_star a
      have e2 : F'.leftMat (π (star a)) = (F'.leftMat (π a))ᴴ := by
        rw [map_star]; exact F'.regular.left_star (π a)
      rw [conjTranspose_mul, conjTranspose_mul, e1, e2, conjTranspose_conjTranspose,
        conjTranspose_conjTranspose] at h
      exact h.symm,
    fun b => by
      have h := congrArg conjTranspose
        (pullCoord_rightMat (F := F) (F' := F') (π := π) (star (unop b)))
      have e1 : F.rightMat (op (star (unop b))) = (F.rightMat b)ᴴ := F.regular.right_star (unop b)
      have e2 : F'.rightMat (op (π (star (unop b)))) = (F'.rightMat (op (π (unop b))))ᴴ := by
        rw [map_star]; exact F'.regular.right_star (π (unop b))
      rw [conjTranspose_mul, conjTranspose_mul, e1, e2, conjTranspose_conjTranspose,
        conjTranspose_conjTranspose] at h
      exact h.symm⟩

/-- The matrix of the unit comparison of the pullback is the adjoint of the coordinate matrix of
    `π`. -/
@[simp] theorem mat_pullUnit : mat (pullUnit (F := F) (F' := F') (π := π)) = (pullCoord F F' π)ᴴ :=
  rfl

/-- **The unit comparison is an isometry.** -/
theorem pullUnit_isometry (hπ : Function.Surjective π) (P : PullSupport F F' π) :
    pullUnit (F := F) (F' := F') (π := π) ≫ adj pullUnit = 𝟙 _ :=
  BimHom.ext (by
    change ((pullCoord F F' π)ᴴ)ᴴ * (pullCoord F F' π)ᴴ = 1
    rw [conjTranspose_conjTranspose, pullCoord_mul_adj hπ P])

/-- **Its range projection is left multiplication by the central support.** -/
theorem mat_pullUnit_range (P : PullSupport F F' π) :
    mat (adj (pullUnit (F := F) (F' := F') (π := π)) ≫ pullUnit) = F.leftMat P.p := by
  change (pullCoord F F' π)ᴴ * ((pullCoord F F' π)ᴴ)ᴴ = F.leftMat P.p
  rw [conjTranspose_conjTranspose, pullCoord_adj_mul P]

/-- The basis of `K'` in the image of the basis of `K`, through the adjoint coordinates. -/
theorem sum_star_pullCoord (hπ : Function.Surjective π) (P : PullSupport F F' π) (j : Fin F'.k) :
    ∑ i, star (pullCoord F F' π j i) • π (F.b i) = F'.b j := by
  obtain ⟨s, hs⟩ := hπ (F'.b j)
  have e : ∀ i, star (pullCoord F F' π j i) = F.τ (F.b i * (s * P.p)) := by
    intro i
    rw [pullCoord_apply, RefFrobenius.star_tau_b, ← map_star, F.sa, ← hs, ← map_mul, ← P.tau,
      mul_assoc]
  simp only [e, ← map_smul, ← map_sum]
  rw [F.expand, map_mul, P.map_p, mul_one, hs]

/-- **The left actions agree through the coordinate change.** -/
theorem actL_pullCoord (hπ : Function.Surjective π) (P : PullSupport F F' π) (M : BimCat F') :
    actL (pullObj (F := F) π M) * ((pullCoord F F' π)ᴴ ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) =
      actL M := by
  have key : ∀ j, M.bim.left (F'.b j) = ∑ i, star (pullCoord F F' π j i) • M.bim.left (π (F.b i)) := by
    intro j
    rw [← sum_star_pullCoord hπ P j, map_sum]
    simp only [map_smul]
  ext m ⟨j, q⟩
  simp only [actL, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [key, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The right actions agree through the coordinate change.** -/
theorem actR_pullCoord (hπ : Function.Surjective π) (P : PullSupport F F' π) (M : BimCat F') :
    actR (pullObj (F := F) π M) * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (pullCoord F F' π)ᴴ) =
      actR M := by
  have key : ∀ j, M.bim.right (op (F'.b j)) =
      ∑ i, star (pullCoord F F' π j i) • M.bim.right (op (π (F.b i))) := by
    intro j
    rw [← sum_star_pullCoord hπ P j, Finset.op_sum, map_sum]
    simp only [op_smul, map_smul]
  ext m ⟨q, j⟩
  simp only [actR, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type_right,
    kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [key, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

section Steps

variable {m k k' d1 dp d' : Type*} [Fintype m] [Fintype k] [Fintype k'] [Fintype d1] [Fintype dp]
  [Fintype d']

/-- Matrix step for the unitor of the pullback: under the range hypotheses on the embeddings, the
    compressed action is unitary. -/
theorem pull_unitor_step (AL : Matrix m k ℂ) (E1 : Matrix k d1 ℂ) (T : Matrix k k' ℂ)
    (Ep : Matrix k' dp ℂ) (E' : Matrix k' d' ℂ) (AL' : Matrix m k' ℂ) (P1 : Matrix k k ℂ)
    (Pp : Matrix k' k' ℂ) (h1 : E1 * E1ᴴ = P1) (hp : Ep * Epᴴ = Pp) (hE' : Pp * E' = E')
    (hT : P1 * T = T * Pp) (hA : AL * T = AL') :
    AL * E1 * (E1ᴴ * T * Ep) * (Epᴴ * E') = AL' * E' := by
  calc AL * E1 * (E1ᴴ * T * Ep) * (Epᴴ * E') = AL * (E1 * E1ᴴ) * T * ((Ep * Epᴴ) * E') := by
        simp only [Matrix.mul_assoc]
    _ = AL * (T * Pp) * E' := by rw [h1, hp, hE', Matrix.mul_assoc AL P1 T, hT]
    _ = AL' * E' := by rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hE']

end Steps

/-- **The left unitor through the pullback.** -/
theorem pull_leftUnitor (hπ : Function.Surjective π) (P : PullSupport F F' π) (M : BimCat F') :
    pullHom (F := F) (π := π) (λ_ M).hom =
      (pullTensor hπ (𝟙_ (BimCat F')) M).inv ≫ (pullUnit ▷ pullObj π M) ≫
        (λ_ (pullObj π M)).hom := by
  apply BimHom.ext
  refine (pull_unitor_step (actL (pullObj (F := F) π M)) (bc (unitObj F) (pullObj π M)).E
    ((pullCoord F F' π)ᴴ ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ))
    ((bc (pullObj (F := F) π (unitObj F')) (pullObj π M)).E : Matrix (Fin F'.k × M.bim.ι) _ ℂ)
    (bc (unitObj F') M).E (actL M)
    ((unitObj F).bim.balancing (pullObj (F := F) π M).bim F.toSeparability)
    ((unitObj F').bim.balancing M.bim F'.toSeparability)
    (bc _ _).range ((bc _ _).range.trans (pull_balancing π hπ (unitObj F') M))
    (bc (unitObj F') M).balancing_E ?_ (actL_pullCoord hπ P M)).symm
  rw [← pull_balancing (F := F) π hπ (unitObj F') M]
  exact RefBimodule.balancing_tensor_comm F.toSeparability (pullUnit (F := F) (F' := F') (π := π))
    (𝟙 (pullObj (F := F) π M))

/-- **The right unitor through the pullback.** -/
theorem pull_rightUnitor (hπ : Function.Surjective π) (P : PullSupport F F' π) (M : BimCat F') :
    pullHom (F := F) (π := π) (ρ_ M).hom =
      (pullTensor hπ M (𝟙_ (BimCat F'))).inv ≫ (pullObj π M ◁ pullUnit) ≫
        (ρ_ (pullObj π M)).hom := by
  apply BimHom.ext
  refine (pull_unitor_step (actR (pullObj (F := F) π M)) (bc (pullObj π M) (unitObj F)).E
    ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (pullCoord F F' π)ᴴ)
    ((bc (pullObj (F := F) π M) (pullObj π (unitObj F'))).E : Matrix (M.bim.ι × Fin F'.k) _ ℂ)
    (bc M (unitObj F')).E (actR M)
    ((pullObj (F := F) π M).bim.balancing (unitObj F).bim F.toSeparability)
    (M.bim.balancing (unitObj F').bim F'.toSeparability)
    (bc _ _).range ((bc _ _).range.trans (pull_balancing π hπ M (unitObj F')))
    (bc M (unitObj F')).balancing_E ?_ (actR_pullCoord hπ P M)).symm
  rw [← pull_balancing (F := F) π hπ M (unitObj F')]
  exact RefBimodule.balancing_tensor_comm F.toSeparability (𝟙 (pullObj (F := F) π M))
    (pullUnit (F := F) (F' := F') (π := π))

end BimCat

end SymPlGH.Evaluation.Odd.Chains
