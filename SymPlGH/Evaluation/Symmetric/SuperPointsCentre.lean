module

public import SymPlGH.Evaluation.Symmetric.SuperPointsCurl
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The graded centre projection on odd points

See Lemmas 17.16 and 17.19. A full monoidal functor carries an object
without points to an object without points (`copointFree_of_full`): at the pointed cut category the fermion, the image
of an object of the completed palette without points, has no points.

On orthonormal even points `U` and odd points `W` with a product with coordinates `M`, a curl `θ` that is `+1` on the
even and `-1` on the odd points and a crossing `c` flipping the tensor points with the sign of the parities, the
composite `m c (θ ⊗ 1) m^*`, cut down by the projection `Π` onto the points at every leg, carries an odd point `W_j` to
`Σ_k X(j, k) W_k` with `X(j, k) = Σ M̄(U_a W_b → W_j) M(W_b U_a → W_k) - Σ M̄(W_a U_b → W_j) M(U_b W_a → W_k)`
(`oddPoint_centreProj`): the mixed components of the coproduct pass the curl and the crossing, an even point before an
odd point without a sign and an odd point before an even point with the sign `-1`. It vanishes on the odd points
exactly when these coordinates cancel (`OddCentreCancels`, `oddPoint_centreProj_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v u' v'

/-! ## Objects without points under a full monoidal functor -/

section Copoint

variable {K : Type u'} [Category.{v'} K] [MonoidalCategory K] [Preadditive K]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [MonoidalCategory Q]

end Copoint

/-! ## The centre projection on odd points -/

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q} {V f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ V)} {W : Fin m' → (f ⟶ V)} {ε : f ⊗ f ≅ 𝟙_ Q} {mul : V ⊗ V ⟶ V}
  {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}

/-- **The coordinates of the centre projection on the odd points**:
`X(j, k) = Σ M̄(U_a W_b → W_j) M(W_b U_a → W_k) - Σ M̄(W_a U_b → W_j) M(U_b W_a → W_k)`. -/
def oddCentreCoeff (M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ) (j k : Fin m') : ℂ :=
  ∑ a, ∑ b, star (M (.inl a) (.inr b) (.inr j)) * M (.inr b) (.inl a) (.inr k) -
    ∑ a, ∑ b, star (M (.inr a) (.inl b) (.inr j)) * M (.inl b) (.inr a) (.inr k)

/-- **The coordinates of the centre projection on the odd points cancel.** -/
def OddCentreCancels (M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ) : Prop :=
  ∀ j k : Fin m', oddCentreCoeff M j k = 0

/-- Triple sums of scalar multiples of maps. -/
theorem sum_sum_sum_smul {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {X Y : Q} (F : ι → κ → μ → ℂ)
    (w : μ → (X ⟶ Y)) : ∑ a, ∑ b, ∑ k, F a b k • w k = ∑ k, (∑ a, ∑ b, F a b k) • w k := by
  simp only [Finset.sum_smul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_comm

variable (ho : SuperPointsOrth d U W) (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0)
include ho hf0

/-- A map from the fermion followed by the product and the projection onto the points is the combination of the odd
points with its pairings. -/
theorem oddMap_mul_superProj (x : f ⟶ V ⊗ V) (cf : Fin m' → ℂ) (hx : ∀ n, x ≫ mul ≫ d.adjoint (W n) = cf n • 𝟙 f) :
    x ≫ mul ≫ superProj d U W = ∑ k, cf k • W k := by
  have h0 : ∀ i, x ≫ mul ≫ d.adjoint (U i) ≫ U i = 0 := fun i => by
    rw [← Category.assoc, ← Category.assoc, eq_zero_of_copoint (d := d) hf0 (Iso.refl _) ((x ≫ mul) ≫ d.adjoint (U i)),
      Limits.zero_comp]
  have h1 : ∀ k, x ≫ mul ≫ d.adjoint (W k) ≫ W k = cf k • W k := fun k => by
    rw [← Category.assoc, ← Category.assoc, Category.assoc x, hx k, Linear.smul_comp, Category.id_comp]
  simp only [superProj, Preadditive.comp_add, Preadditive.comp_sum, h0, h1, Finset.sum_const_zero, zero_add]

/-- Tensor points of the points are fixed by the tensor square of the projection onto the points. -/
theorem oe_superProj_tensor (b : Fin m') (a : Fin m) :
    (W b ⊗ₘ U a) ≫ (superProj d U W ⊗ₘ superProj d U W) = W b ⊗ₘ U a := by
  rw [tensorHom_comp_tensorHom, oddPoint_superProj ho hf0, point_superProj ho hf0]

/-- The super projection on a tensor of an even and an odd point. -/
theorem eo_superProj_tensor (b : Fin m) (a : Fin m') :
    (U b ⊗ₘ W a) ≫ (superProj d U W ⊗ₘ superProj d U W) = U b ⊗ₘ W a := by
  rw [tensorHom_comp_tensorHom, oddPoint_superProj ho hf0, point_superProj ho hf0]

variable (hM : SuperMulCoords d U W ε mul M)
include hM

/-- **A tensor point of an odd and an even point under the product cut down by the points**: its coordinates. -/
theorem oe_mul_superProj (b : Fin m') (a : Fin m) :
    (ρ_ f).inv ≫ (W b ⊗ₘ U a) ≫ (superProj d U W ⊗ₘ superProj d U W) ≫ mul ≫ superProj d U W =
      ∑ k, M (.inr b) (.inl a) (.inr k) • W k := by
  rw [reassoc_of% (oe_superProj_tensor ho hf0 b a), ← Category.assoc]
  exact oddMap_mul_superProj ho hf0 _ _ fun n => by rw [Category.assoc]; exact hM.oe b a n

/-- **A tensor point of an even and an odd point under the product cut down by the points**: its coordinates. -/
theorem eo_mul_superProj (b : Fin m) (a : Fin m') :
    (λ_ f).inv ≫ (U b ⊗ₘ W a) ≫ (superProj d U W ⊗ₘ superProj d U W) ≫ mul ≫ superProj d U W =
      ∑ k, M (.inl b) (.inr a) (.inr k) • W k := by
  rw [reassoc_of% (eo_superProj_tensor ho hf0 b a), ← Category.assoc]
  exact oddMap_mul_superProj ho hf0 _ _ fun n => by rw [Category.assoc]; exact hM.eo b a n

variable {θ : V ⟶ V} {c : V ⊗ V ⟶ V ⊗ V} (hθe : ∀ a, U a ≫ θ = U a) (hθo : ∀ j, W j ≫ θ = -W j)
  (hX : SuperCrossFlips U W c)
include hθe hθo hX

/-- **The centre projection on an odd point** (Lemmas 17.19 and 17.16): `m c (θ ⊗ 1) m^*`, cut down by the
projection onto the points at every leg, carries `W_j` to `Σ_k X(j, k) W_k`. -/
theorem oddPoint_centreProj (j : Fin m') :
    W j ≫ superProj d U W ≫ d.adjoint mul ≫ (superProj d U W ⊗ₘ superProj d U W) ≫ (θ ▷ V) ≫ c ≫
        (superProj d U W ⊗ₘ superProj d U W) ≫ mul ≫ superProj d U W =
      ∑ k, oddCentreCoeff M j k • W k := by
  have e1 : ∀ a b, (λ_ f).inv ≫ (U a ⊗ₘ W b) ≫ (θ ▷ V) ≫ c ≫ (superProj d U W ⊗ₘ superProj d U W) ≫ mul ≫
      superProj d U W = ∑ k, M (.inr b) (.inl a) (.inr k) • W k := fun a b => by
    rw [reassoc_of% (curlCross_eo hθe hX a b), oe_mul_superProj ho hf0 hM]
  have e2 : ∀ a b, (ρ_ f).inv ≫ (W a ⊗ₘ U b) ≫ (θ ▷ V) ≫ c ≫ (superProj d U W ⊗ₘ superProj d U W) ≫ mul ≫
      superProj d U W = ∑ k, (-M (.inl b) (.inr a) (.inr k)) • W k := fun a b => by
    rw [reassoc_of% (curlCross_oe hθo hX a b), Preadditive.neg_comp, Category.assoc, eo_mul_superProj ho hf0 hM,
      ← Finset.sum_neg_distrib]
    simp only [neg_smul]
  rw [← Category.assoc, oddPoint_superProj ho hf0, reassoc_of% (oddPoint_adjoint_mul_superProj hf0 hM j)]
  simp only [Preadditive.add_comp, Preadditive.sum_comp, Linear.smul_comp, Category.assoc, e1, e2, Finset.smul_sum,
    smul_smul]
  rw [sum_sum_sum_smul, sum_sum_sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← add_smul, oddCentreCoeff]
  congr 1
  simp only [mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- **The centre projection vanishes on the odd points** when its odd coordinates cancel. -/
theorem oddPoint_centreProj_eq_zero (hcan : OddCentreCancels M) (j : Fin m') :
    W j ≫ superProj d U W ≫ d.adjoint mul ≫ (superProj d U W ⊗ₘ superProj d U W) ≫ (θ ▷ V) ≫ c ≫
        (superProj d U W ⊗ₘ superProj d U W) ≫ mul ≫ superProj d U W = 0 := by
  rw [oddPoint_centreProj ho hf0 hM hθe hθo hX j]
  simp only [hcan j, zero_smul, Finset.sum_const_zero]

end SymPlGH.Evaluation.Symmetric
