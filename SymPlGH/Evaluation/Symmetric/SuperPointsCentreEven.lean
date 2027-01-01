module

public import SymPlGH.Evaluation.Symmetric.SuperPointsCentre

/-!
# The graded centre projection on even points

See Lemmas 17.16 and 17.19. The companion of `oddPoint_centreProj`. On
orthonormal even points `U` and odd points `W` with a product with coordinates `M`, a curl `θ` that is `+1` on the
even and `-1` on the odd points and a crossing `c` flipping the tensor points with the sign of the parities, the
composite `m c (θ ⊗ 1) m^*`, cut down by the projection `Π` onto the points at every leg, carries an even point `U_i`
to `Σ_n X(i, n) U_n` with `X(i, n) = Σ M̄(U_a U_b → U_i) M(U_b U_a → U_n) + Σ M̄(W_a W_b → U_i) M(W_b W_a → U_n)`
(`evenPoint_centreProj`): the even tensor points pass the curl and the crossing literally, and the odd tensor points
`ε^*(W_a ⊗ W_b)` pass with the product `θ_f c_(f,f) = (-1)(-1) = 1`; the mixed components of the coproduct of an even
point vanish, being maps between `𝟙` and `f`.

The projection `Π` is self-adjoint and idempotent (`superProj_adjoint`, `superProj_idem`), and a crossing cut down by
`Π ⊗ Π` on both sides still flips the tensor points with the sign of the parities (`superCrossFlips_compress`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q} {V f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ V)} {W : Fin m' → (f ⟶ V)} {ε : f ⊗ f ≅ 𝟙_ Q} {mul : V ⊗ V ⟶ V}
  {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}

/-- **The coordinates of the centre projection on the even points**:
`X(i, n) = Σ M̄(U_a U_b → U_i) M(U_b U_a → U_n) + Σ M̄(W_a W_b → U_i) M(W_b W_a → U_n)`. -/
def evenCentreCoeff (M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ) (i n : Fin m) : ℂ :=
  ∑ a, ∑ b, star (M (.inl a) (.inl b) (.inl i)) * M (.inl b) (.inl a) (.inl n) +
    ∑ a, ∑ b, star (M (.inr a) (.inr b) (.inl i)) * M (.inr b) (.inr a) (.inl n)

/-- **The projection onto the points is self-adjoint.** -/
theorem superProj_adjoint : d.adjoint (superProj d U W) = superProj d U W := by
  rw [superProj, map_add, map_sum, map_sum]
  simp only [d.adjoint_comp, d.adjoint_adjoint]

variable (ho : SuperPointsOrth d U W) (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0)
include ho hf0

/-- **The projection onto the points is idempotent.** -/
theorem superProj_idem : superProj d U W ≫ superProj d U W = superProj d U W := by
  calc superProj d U W ≫ superProj d U W =
        (∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (W j) ≫ W j) ≫ superProj d U W := rfl
    _ = superProj d U W := by
        simp only [Preadditive.add_comp, Preadditive.sum_comp, Category.assoc, point_superProj ho hf0,
          oddPoint_superProj ho hf0]
        rfl

/-- Tensor points of two even points are fixed by the tensor square of the projection onto the points. -/
theorem ee_superProj_tensor (a b : Fin m) :
    (U a ⊗ₘ U b) ≫ (superProj d U W ⊗ₘ superProj d U W) = U a ⊗ₘ U b := by
  rw [tensorHom_comp_tensorHom, point_superProj ho hf0, point_superProj ho hf0]

/-- Tensor points of two odd points are fixed by the tensor square of the projection onto the points. -/
theorem oo_superProj_tensor (a b : Fin m') :
    (W a ⊗ₘ W b) ≫ (superProj d U W ⊗ₘ superProj d U W) = W a ⊗ₘ W b := by
  rw [tensorHom_comp_tensorHom, oddPoint_superProj ho hf0, oddPoint_superProj ho hf0]

/-- **A crossing cut down by the projection onto the points on both sides** flips the tensor points with the sign of
the parities when the crossing does. -/
theorem superCrossFlips_compress {c : V ⊗ V ⟶ V ⊗ V} (hX : SuperCrossFlips U W c) :
    SuperCrossFlips U W ((superProj d U W ⊗ₘ superProj d U W) ≫ c ≫ (superProj d U W ⊗ₘ superProj d U W)) where
  ee a b := by
    rw [reassoc_of% (ee_superProj_tensor ho hf0 a b), reassoc_of% (hX.ee a b), ee_superProj_tensor ho hf0]
  eo a b := by
    rw [reassoc_of% (eo_superProj_tensor ho hf0 a b), reassoc_of% (hX.eo a b), oe_superProj_tensor ho hf0]
  oe a b := by
    rw [reassoc_of% (oe_superProj_tensor ho hf0 a b), reassoc_of% (hX.oe a b), eo_superProj_tensor ho hf0]
  oo a b := by
    rw [reassoc_of% (oo_superProj_tensor ho hf0 a b), reassoc_of% (hX.oo a b), Preadditive.neg_comp,
      oo_superProj_tensor ho hf0]

/-- A map from the unit followed by the product and the projection onto the points is the combination of the even
points with its pairings. -/
theorem evenMap_mul_superProj (x : 𝟙_ Q ⟶ V ⊗ V) (cf : Fin m → ℂ)
    (hx : ∀ n, x ≫ mul ≫ d.adjoint (U n) = cf n • 𝟙 _) :
    x ≫ mul ≫ superProj d U W = ∑ k, cf k • U k := by
  have h0 : ∀ j, x ≫ mul ≫ d.adjoint (W j) ≫ W j = 0 := fun j => by
    rw [← Category.assoc, ← Category.assoc, hf0 ((x ≫ mul) ≫ d.adjoint (W j)), Limits.zero_comp]
  have h1 : ∀ k, x ≫ mul ≫ d.adjoint (U k) ≫ U k = cf k • U k := fun k => by
    rw [← Category.assoc, ← Category.assoc, Category.assoc x, hx k, Linear.smul_comp, Category.id_comp]
  simp only [superProj, Preadditive.comp_add, Preadditive.comp_sum, h0, h1, Finset.sum_const_zero, add_zero]

variable (hM : SuperMulCoords d U W ε mul M)
include hM

/-- **A tensor point of two even points under the product cut down by the points**: its coordinates. -/
theorem ee_mul_superProj (b a : Fin m) :
    (λ_ (𝟙_ Q)).inv ≫ (U b ⊗ₘ U a) ≫ (superProj d U W ⊗ₘ superProj d U W) ≫ mul ≫ superProj d U W =
      ∑ k, M (.inl b) (.inl a) (.inl k) • U k := by
  rw [reassoc_of% (ee_superProj_tensor ho hf0 b a), ← Category.assoc]
  exact evenMap_mul_superProj ho hf0 _ _ fun n => by rw [Category.assoc]; exact hM.ee b a n

/-- **A tensor point of two odd points under the product cut down by the points**: its coordinates. -/
theorem oo_mul_superProj (b a : Fin m') :
    ε.inv ≫ (W b ⊗ₘ W a) ≫ (superProj d U W ⊗ₘ superProj d U W) ≫ mul ≫ superProj d U W =
      ∑ k, M (.inr b) (.inr a) (.inl k) • U k := by
  rw [reassoc_of% (oo_superProj_tensor ho hf0 b a), ← Category.assoc]
  exact evenMap_mul_superProj ho hf0 _ _ fun n => by rw [Category.assoc]; exact hM.oo b a n

variable (hε : d.adjoint ε.hom = ε.inv) {θ : V ⟶ V} {c : V ⊗ V ⟶ V ⊗ V} (hθe : ∀ a, U a ≫ θ = U a)
  (hθo : ∀ j, W j ≫ θ = -W j) (hX : SuperCrossFlips U W c)
include hε hθe hθo hX

/-- **The centre projection on an even point** (Lemmas 17.19 and 17.16): `m c (θ ⊗ 1) m^*`, cut down by the
projection onto the points at every leg, carries `U_i` to `Σ_n X(i, n) U_n`. -/
theorem evenPoint_centreProj (i : Fin m) :
    U i ≫ superProj d U W ≫ d.adjoint mul ≫ (superProj d U W ⊗ₘ superProj d U W) ≫ (θ ▷ V) ≫ c ≫
        (superProj d U W ⊗ₘ superProj d U W) ≫ mul ≫ superProj d U W =
      ∑ n, evenCentreCoeff M i n • U n := by
  have e1 : ∀ a b, (λ_ (𝟙_ Q)).inv ≫ (U a ⊗ₘ U b) ≫ (θ ▷ V) ≫ c ≫ (superProj d U W ⊗ₘ superProj d U W) ≫ mul ≫
      superProj d U W = ∑ k, M (.inl b) (.inl a) (.inl k) • U k := fun a b => by
    rw [reassoc_of% (curlCross_even hθe hX a b), ee_mul_superProj ho hf0 hM]
  have e2 : ∀ a b, ε.inv ≫ (W a ⊗ₘ W b) ≫ (θ ▷ V) ≫ c ≫ (superProj d U W ⊗ₘ superProj d U W) ≫ mul ≫
      superProj d U W = ∑ k, M (.inr b) (.inr a) (.inl k) • U k := fun a b => by
    rw [reassoc_of% (curlCross_odd hθo hX a b), oo_mul_superProj ho hf0 hM]
  rw [← Category.assoc, point_superProj ho hf0, reassoc_of% (point_adjoint_mul_superProj hf0 hε hM i)]
  simp only [Preadditive.add_comp, Preadditive.sum_comp, Linear.smul_comp, Category.assoc, e1, e2, Finset.smul_sum,
    smul_smul]
  rw [sum_sum_sum_smul, sum_sum_sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← add_smul, evenCentreCoeff]

end SymPlGH.Evaluation.Symmetric
