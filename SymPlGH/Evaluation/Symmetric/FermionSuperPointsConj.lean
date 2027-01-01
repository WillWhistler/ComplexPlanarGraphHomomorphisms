module

public import SymPlGH.Evaluation.Symmetric.FermionSuperPoints

/-!
# Super points along a unitary

See Lemmas 17.16 and 17.27. Orthonormal even and odd
points of `W` carrying a superalgebra in coordinates are carried along a unitary `o : W ⟶ W'` with inverse `i = o†`:
the points `U ≫ o`, `V ≫ o` resolve `i ≫ Pr ≫ o`, and the product `(i ⊗ i) ≫ μ ≫ o` and the unit `η ≫ o` have the
same coefficients (`SuperPoints.conj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K] [MonoidalPreadditive K]
  [MonoidalLinear ℂ K] {m m' : ℕ}

namespace SuperPoints

variable {dK : MonoidalDagger K} {f W W' : K} {ε : f ⊗ f ≅ 𝟙_ K} {Pr : W ⟶ W} {U : Fin m → (𝟙_ K ⟶ W)}
  {V : Fin m' → (f ⟶ W)} {μ : W ⊗ W ⟶ W} {η : 𝟙_ K ⟶ W} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
  {e : Fin m ⊕ Fin m' → ℂ}

/-- The tensor of `x ≫ o` and `y ≫ o`, followed by `i ⊗ i`, is `x ⊗ y`. -/
theorem conj_tensor (o : W ⟶ W') (i : W' ⟶ W) (hoi : o ≫ i = 𝟙 W) {X Y : K} (x : X ⟶ W) (y : Y ⟶ W) :
    ((x ≫ o) ⊗ₘ (y ≫ o)) ≫ (i ⊗ₘ i) = x ⊗ₘ y := by
  rw [tensorHom_comp_tensorHom, Category.assoc, Category.assoc, hoi, Category.comp_id, Category.comp_id]

/-- **Super points along a unitary**: for `o : W ⟶ W'` with inverse `i = o†`, the points `U ≫ o` and `V ≫ o` are
super points of `i ≫ Pr ≫ o` for the product `(i ⊗ i) ≫ μ ≫ o` and the unit `η ≫ o`, with the same coefficients. -/
theorem conj (hP : SuperPoints dK ε Pr U V μ η M e) (o : W ⟶ W') (i : W' ⟶ W) (hoi : o ≫ i = 𝟙 W)
    (hadj : dK.adjoint o = i) :
    SuperPoints dK ε (i ≫ Pr ≫ o) (fun k => U k ≫ o) (fun k => V k ≫ o) ((i ⊗ₘ i) ≫ μ ≫ o) (η ≫ o) M e where
  orthU a b := by
    rw [dK.adjoint_comp, hadj, Category.assoc, ← Category.assoc o, hoi, Category.id_comp]
    exact hP.orthU a b
  orthV a b := by
    rw [dK.adjoint_comp, hadj, Category.assoc, ← Category.assoc o, hoi, Category.id_comp]
    exact hP.orthV a b
  total := by
    rw [hP.total, Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp, Preadditive.sum_comp,
      Preadditive.comp_sum, Preadditive.comp_sum]
    simp only [dK.adjoint_comp, hadj, Category.assoc]
  ee a b := by
    rw [← Category.assoc ((U a ≫ o) ⊗ₘ (U b ≫ o)), conj_tensor o i hoi,
      ← Category.assoc ((U a) ⊗ₘ (U b)) μ o, ← Category.assoc, hP.ee, Preadditive.sum_comp]
    simp only [Linear.smul_comp]
  eo a b := by
    rw [← Category.assoc ((U a ≫ o) ⊗ₘ (V b ≫ o)), conj_tensor o i hoi,
      ← Category.assoc ((U a) ⊗ₘ (V b)) μ o, ← Category.assoc, hP.eo, Preadditive.sum_comp]
    simp only [Linear.smul_comp]
  oe a b := by
    rw [← Category.assoc ((V a ≫ o) ⊗ₘ (U b ≫ o)), conj_tensor o i hoi,
      ← Category.assoc ((V a) ⊗ₘ (U b)) μ o, ← Category.assoc, hP.oe, Preadditive.sum_comp]
    simp only [Linear.smul_comp]
  oo a b := by
    rw [← Category.assoc ((V a ≫ o) ⊗ₘ (V b ≫ o)), conj_tensor o i hoi,
      ← Category.assoc ((V a) ⊗ₘ (V b)) μ o, ← Category.assoc, hP.oo, Preadditive.sum_comp]
    simp only [Linear.smul_comp]
  unit := by
    rw [hP.unit, Preadditive.sum_comp]
    simp only [Linear.smul_comp]
  shapeM := hP.shapeM
  shapeE := hP.shapeE

end SuperPoints

end SymPlGH.Evaluation.Symmetric
