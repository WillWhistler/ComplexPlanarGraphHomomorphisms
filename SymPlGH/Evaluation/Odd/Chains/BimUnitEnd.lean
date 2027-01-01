module

public import SymPlGH.Evaluation.Odd.Chains.BimRecast

/-!
# Maps of the regular bimodule are multiplications by central elements

See Section 43. In the coordinates of a normalization of a star algebra `A` of matrices, the
coordinates of `y` are obtained from those of `1` by right multiplication (`rightMat_mulVec`), so a
map of the regular bimodule, commuting with right multiplications, is left multiplication by the
element whose coordinates are the image of those of `1` (`mat_eq_leftMat`). This element is central;
for a self-adjoint idempotent map it is a self-adjoint idempotent (`exists_central_projection`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite

variable {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)}
  (F : RefFrobenius A)

namespace RefFrobenius

/-- The coordinates of an element in the orthonormal basis. -/
def coordV (y : A) : Fin F.k → ℂ := fun i => F.τ (F.b i * y)

/-- The left multiplication matrix acts on coordinate vectors as left multiplication. -/
theorem leftMat_mulVec (a y : A) : F.leftMat a *ᵥ F.coordV y = F.coordV (a * y) := by
  ext i
  simp only [mulVec, dotProduct, coordV]
  change ∑ j, F.τ (F.b i * (a * F.b j)) * F.τ (F.b j * y) = F.τ (F.b i * (a * y))
  simp only [← mul_assoc]
  exact F.sum_tau_tau _ _

/-- The right multiplication matrix of `y` sends the coordinates of `1` to the coordinates of `y`. -/
theorem rightMat_mulVec (y : A) : F.rightMat (op y) *ᵥ F.coordV 1 = F.coordV y := by
  ext i
  simp only [mulVec, dotProduct, coordV]
  change ∑ j, F.τ (F.b i * (F.b j * y)) * F.τ (F.b j * 1) = F.τ (F.b i * y)
  have e : ∀ j, F.τ (F.b i * (F.b j * y)) = F.τ ((y * F.b i) * F.b j) := by
    intro j
    rw [← mul_assoc, F.trace_comm, mul_assoc]
  simp only [e]
  rw [F.sum_tau_tau, mul_one, F.trace_comm]

/-- The coordinate vector of a basis expansion is its coefficient vector. -/
theorem coordV_sum (v : Fin F.k → ℂ) : F.coordV (∑ j, v j • F.b j) = v := by
  ext i
  simp only [coordV, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, F.orthonormal, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Elements with equal coordinate vectors are equal. -/
theorem eq_of_coordV {a b : A} (h : F.coordV a = F.coordV b) : a = b := by
  rw [← F.expand a, ← F.expand b]
  exact Finset.sum_congr rfl fun i _ => by rw [show F.τ (F.b i * a) = F.coordV a i from rfl, h]; rfl

/-- An element of the algebra is determined by its left multiplication matrix. -/
theorem leftMat_injective {a b : A} (h : F.leftMat a = F.leftMat b) : a = b := by
  apply F.eq_of_coordV
  have := congrArg (fun M => M *ᵥ F.coordV 1) h
  simpa only [leftMat_mulVec, mul_one] using this

end RefFrobenius

namespace BimCat

/-- The element of a map of the regular bimodule: the image of the unit. -/
def unitElt (f : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) : A := ∑ j, (mat f *ᵥ F.coordV 1) j • F.b j

/-- **A map of the regular bimodule is left multiplication by its element.** -/
theorem mat_eq_leftMat (f : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) : mat f = F.leftMat (unitElt F f) := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  simp only [Matrix.toLin'_apply]
  obtain ⟨y, rfl⟩ : ∃ y, F.coordV y = v := ⟨_, F.coordV_sum v⟩
  have hR : mat f * F.rightMat (op y) = F.rightMat (op y) * mat f := f.right_comm (op y)
  have hc : F.leftMat (unitElt F f) *ᵥ F.coordV 1 = mat f *ᵥ F.coordV 1 := by
    rw [F.leftMat_mulVec, mul_one, unitElt]
    exact F.coordV_sum _
  have hLR : F.leftMat (unitElt F f) * F.rightMat (op y) =
      F.rightMat (op y) * F.leftMat (unitElt F f) := F.regular.commute _ _
  rw [← F.rightMat_mulVec y, mulVec_mulVec, hR, ← mulVec_mulVec, ← hc, mulVec_mulVec, ← hLR,
    ← mulVec_mulVec]

/-- **A self-adjoint idempotent map of the regular bimodule is left multiplication by a central
self-adjoint idempotent.** -/
theorem exists_central_projection (f : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) (idem : f ≫ f = f)
    (sa : adj f = f) :
    ∃ z : A, mat f = F.leftMat z ∧ star z = z ∧ z * z = z ∧ ∀ a : A, z * a = a * z := by
  refine ⟨unitElt F f, mat_eq_leftMat F f, ?_, ?_, fun a => ?_⟩
  · apply F.leftMat_injective
    have h := congrArg BimHom.mat sa
    change (mat f)ᴴ = mat f at h
    rw [mat_eq_leftMat F f] at h
    rw [← h]
    exact F.regular.left_star _
  · apply F.leftMat_injective
    have h := congrArg BimHom.mat idem
    change mat f * mat f = mat f at h
    rw [mat_eq_leftMat F f] at h
    rw [map_mul, h]
  · apply F.leftMat_injective
    have h : mat f * F.leftMat a = F.leftMat a * mat f := f.left_comm a
    rw [mat_eq_leftMat F f] at h
    rw [map_mul, map_mul, h]

end BimCat

end SymPlGH.Evaluation.Odd.Chains
