module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces

@[expose] public section

attribute [local simp] Function.swap

/-!
# Actions by places of a kept compression of a code (Theorem 13.16, Lemma 13.19 and Section 15)

Section 13 (codes on ranges, the category being closed under spans, sums and subobjects), Lemma 13.19
(natural dagger actions by slices), Section 15 (the opening of a code is one copy, the sum of its transported lifts).

A sub-code `K'` of a code `K` on coordinates `v : K'.H → K.H` with product `κ vᴴ m (v ⊗ v)` and unit `κ⁻¹ vᴴ η`
(the rescaled compression of `SubCodeData`) acts by places through `κ` times any action by places `ρ` of `K` read
through `v`, `ρ'_x = κ Σ_h v_(h x) ρ_h`, when the range `v vᴴ` of `v` is closed under the product of `K`, contains its
unit and is closed under its star (`FrobCode.placeAction_keptCompress`). The cup of the sub-code is the cup of `K`
read through `v` (`FrobCode.cupMat_keptCompress`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

/-- Collecting a sum of sums of slices along their coefficients. -/
theorem sum_smul_sum_collect {ι ι' M : Type} [Fintype ι] [Fintype ι'] [AddCommMonoid M] [Module ℂ M]
    (c : ι → ℂ) (w : ι' → ι → ℂ) (θ : ι' → M) :
    ∑ x, c x • ∑ g, w g x • θ g = ∑ g, (∑ x, w g x * c x) • θ g := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun x _ => by rw [mul_comm]

namespace FrobCode

variable {K K' : FrobCode}

/-- **The cup of a rescaled compression is the cup of the code read through the coordinates**: for
`m' = κ vᴴ m (v ⊗ v)`, `η' = κ⁻¹ vᴴ η` and `v vᴴ η = η`, `cup' = (κ̄ κ⁻¹) vᴴ cup v̄`. -/
theorem cupMat_keptCompress (v : Matrix K.H K'.H ℂ) (κ : ℂ)
    (hm : K'.m = κ • (vᴴ * K.m * (v ⊗ₖ v))) (hη : K'.η = κ⁻¹ • (vᴴ * K.η)) (hηQ : v * vᴴ * K.η = K.η) :
    K'.cupMat = (star κ * κ⁻¹) • (vᴴ * K.cupMat * v.map star) := by
  have e : K'.mᴴ * K'.η = (star κ * κ⁻¹) • ((vᴴ ⊗ₖ vᴴ) * (K.mᴴ * K.η)) := by
    rw [hm, hη, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose]
    congr 1
    calc _ = (vᴴ ⊗ₖ vᴴ) * (K.mᴴ * (v * vᴴ * K.η)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hηQ]
  ext a c
  have e' := congrFun (congrFun e (a, c)) ()
  change (K'.mᴴ * K'.η) (a, c) () = _
  rw [e']
  simp only [Matrix.smul_apply, smul_eq_mul, cupMat, cup, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, conjTranspose_apply, Matrix.of_apply, Matrix.map_apply]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => ?_
  ring

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The product law of a kept compression** of a code, for slices read through its coordinates and rescaled by
`κ`, from the product law of the code and the closure of the range under its product. -/
theorem mul_keptCompress (v : Matrix K.H K'.H ℂ) (κ : ℂ) (hm : K'.m = κ • (vᴴ * K.m * (v ⊗ₖ v)))
    (hcl : v * vᴴ * K.m * (v ⊗ₖ v) = K.m * (v ⊗ₖ v)) {θ : K.H → Matrix Y Y ℂ} {θ' : K'.H → Matrix Y Y ℂ}
    (hθ : ∀ h h', θ h * θ h' = ∑ g, K.m g (h, h') • θ g) (hθ' : ∀ x, θ' x = κ • ∑ h, v h x • θ h) (a b : K'.H) :
    θ' a * θ' b = ∑ x, K'.m x (a, b) • θ' x := by
  have l : θ' a * θ' b =
      (κ * κ) • ∑ g, (K.m * (v ⊗ₖ v)) g (a, b) • θ g := by
    rw [hθ', hθ', smul_mul_smul_comm, Finset.sum_mul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    have e : ∀ h, (v h a • θ h) * ∑ h', v h' b • θ h' =
        ∑ h', (v h a * v h' b) • ∑ g, K.m g (h, h') • θ g := fun h => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun h' _ => by rw [smul_mul_smul_comm, hθ]
    rw [Finset.sum_congr rfl fun h _ => e h]
    rw [← Fintype.sum_prod_type' (fun h h' => (v h a * v h' b) • ∑ g, K.m g (h, h') • θ g)]
    rw [sum_smul_sum_collect (fun p : K.H × K.H => v p.1 a * v p.2 b) (fun g p => K.m g p)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Matrix.mul_apply, kroneckerMap_apply]
  have r : ∑ x, K'.m x (a, b) • θ' x =
      (κ * κ) • ∑ g, (v * vᴴ * K.m * (v ⊗ₖ v)) g (a, b) • θ g := by
    simp only [hθ', hm, Matrix.smul_apply, smul_eq_mul, smul_smul]
    have e : ∀ x, (κ * (vᴴ * K.m * (v ⊗ₖ v)) x (a, b) * κ) • ∑ h, v h x • θ h =
        (κ * κ) • ((vᴴ * K.m * (v ⊗ₖ v)) x (a, b) • ∑ h, v h x • θ h) := fun x => by
      rw [smul_smul]
      ring_nf
    rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.smul_sum,
      sum_smul_sum_collect (fun x => (vᴴ * K.m * (v ⊗ₖ v)) x (a, b)) v]
    refine congrArg (HSMul.hSMul _) ?_
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [show v * vᴴ * K.m * (v ⊗ₖ v) = v * (vᴴ * K.m * (v ⊗ₖ v)) by simp only [Matrix.mul_assoc],
      Matrix.mul_apply]
  rw [l, r, hcl]

/-- **The unit law of a kept compression**, from the unit law of the code and the unit in the range. -/
theorem unit_keptCompress (v : Matrix K.H K'.H ℂ) (κ : ℂ) (hκ : κ ≠ 0) (hη : K'.η = κ⁻¹ • (vᴴ * K.η))
    (hηQ : v * vᴴ * K.η = K.η) {θ : K.H → Matrix Y Y ℂ} {θ' : K'.H → Matrix Y Y ℂ}
    (hθu : ∑ h, K.η h () • θ h = 1) (hθ' : ∀ x, θ' x = κ • ∑ h, v h x • θ h) :
    ∑ x, K'.η x () • θ' x = 1 := by
  simp only [hθ', hη, Matrix.smul_apply, smul_eq_mul, smul_smul]
  have e : ∀ x, (κ⁻¹ * (vᴴ * K.η) x () * κ) • ∑ h, v h x • θ h =
      (vᴴ * K.η) x () • ∑ h, v h x • θ h := fun x => by
    congr 1
    field_simp
  rw [Finset.sum_congr rfl fun x _ => e x, sum_smul_sum_collect (fun x => (vᴴ * K.η) x ()) v]
  have e2 : ∀ g, ∑ x, v g x * (vᴴ * K.η) x () = K.η g () := fun g => by
    have e3 := congrFun (congrFun hηQ g) ()
    rw [Matrix.mul_assoc, Matrix.mul_apply] at e3
    exact e3
  simp only [e2]
  exact hθu

/-- **The dagger law of a kept compression**, from the dagger law of the code, the unit in the range and the range
closed under the star. -/
theorem dagger_keptCompress (v : Matrix K.H K'.H ℂ) (κ : ℂ) (hκ : κ ≠ 0) (hm : K'.m = κ • (vᴴ * K.m * (v ⊗ₖ v)))
    (hη : K'.η = κ⁻¹ • (vᴴ * K.η)) (hηQ : v * vᴴ * K.η = K.η)
    (hst : v * vᴴ * (K.cupMatᵀ * v.map star) = K.cupMatᵀ * v.map star) {θ : K.H → Matrix Y Y ℂ}
    {θ' : K'.H → Matrix Y Y ℂ} (hθd : ∀ h, (θ h)ᴴ = ∑ c, K.cup h c • θ c) (hθ' : ∀ x, θ' x = κ • ∑ h, v h x • θ h)
    (a : K'.H) : (θ' a)ᴴ = ∑ c, K'.cup a c • θ' c := by
  have l : (θ' a)ᴴ = star κ • ∑ c, (K.cupMatᵀ * v.map star) c a • θ c := by
    rw [hθ', conjTranspose_smul, conjTranspose_sum]
    congr 1
    have e : ∀ h, (v h a • θ h)ᴴ = star (v h a) • ∑ c, K.cup h c • θ c := fun h => by
      rw [conjTranspose_smul, hθd]
    rw [Finset.sum_congr rfl fun h _ => e h, sum_smul_sum_collect (fun h => star (v h a)) (fun c h => K.cup h c)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.mul_apply, transpose_apply, Matrix.map_apply, cupMat, Matrix.of_apply]
  have r : ∑ c, K'.cup a c • θ' c = κ • ∑ c, (v * K'.cupMatᵀ) c a • θ c := by
    simp only [hθ', smul_smul]
    have e : ∀ c', (K'.cup a c' * κ) • ∑ h, v h c' • θ h =
        κ • (K'.cup a c' • ∑ h, v h c' • θ h) := fun c' => by
      rw [smul_smul, mul_comm]
    rw [Finset.sum_congr rfl fun c' _ => e c', ← Finset.smul_sum, sum_smul_sum_collect (fun c' => K'.cup a c') v]
    first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | (refine congrArg (fun t => t * _) ?_; rfl) | congr 1
  have hc : v * K'.cupMatᵀ = (star κ * κ⁻¹) • (K.cupMatᵀ * v.map star) := by
    rw [cupMat_keptCompress v κ hm hη hηQ, transpose_smul, Matrix.mul_smul, ← hst]
    congr 1
    rw [transpose_mul, transpose_mul, show (v.map star)ᵀ = vᴴ from rfl, show (vᴴ)ᵀ = v.map star from rfl]
    simp only [Matrix.mul_assoc]
  rw [l, r, hc]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine congrArg (fun t => t • _) ?_
  field_simp

/-- **A kept compression of a code acts by places through the action of the code read through its coordinates**
(Theorem 13.16, Lemma 13.19 and Section 15): for a sub-code `K'` on coordinates `v` with product
`κ vᴴ m (v ⊗ v)` and unit
`κ⁻¹ vᴴ η`, `κ ≠ 0`, whose range `v vᴴ` is closed under the product of `K` (`hcl`), contains its unit (`hηQ`) and is
closed under its star (`hst`), an action by places `ρ` of `K` gives the action by places `ρ'_x = κ Σ_h v_(h x) ρ_h` of
`K'`. -/
theorem placeAction_keptCompress (v : Matrix K.H K'.H ℂ) (κ : ℂ) (hκ : κ ≠ 0)
    (hm : K'.m = κ • (vᴴ * K.m * (v ⊗ₖ v))) (hη : K'.η = κ⁻¹ • (vᴴ * K.η))
    (hcl : v * vᴴ * K.m * (v ⊗ₖ v) = K.m * (v ⊗ₖ v)) (hηQ : v * vᴴ * K.η = K.η)
    (hst : v * vᴴ * (K.cupMatᵀ * v.map star) = K.cupMatᵀ * v.map star)
    {ρ : Matrix Y (K.H × Y) ℂ} (hρ : K.PlaceAction ρ) {ρ' : Matrix Y (K'.H × Y) ℂ}
    (hρ' : ∀ x, placeSlice ρ' x = κ • ∑ h, v h x • placeSlice ρ h) : K'.PlaceAction ρ' :=
  ⟨mul_keptCompress v κ hm hcl hρ.mul hρ', unit_keptCompress v κ hκ hη hηQ hρ.unit hρ',
    dagger_keptCompress v κ hκ hm hη hηQ hst hρ.dagger hρ'⟩

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
