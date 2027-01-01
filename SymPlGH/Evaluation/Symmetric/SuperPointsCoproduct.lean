module

public import SymPlGH.Decision.Spaces.Graded.Presented
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The coproduct of a superalgebra of even and odd points

See Lemmas 17.16 and 17.19. Let an object `V` of a monoidal linear dagger
category carry orthonormal even points `U_i : 𝟙 → V` and orthonormal odd points `W_j : f → V`, where `f` has a unitary
square `ε : f ⊗ f ≅ 𝟙` and no points, `Hom(𝟙, f) = 0`. Let `Π = Σ U_i^† U_i + Σ W_j^† W_j` be the projection onto
their span (`superProj`). A product `m : V ⊗ V → V` has coordinates on the points when the four pairings of the
products of two points with a third are the scalars `M_ee`, `M_eo`, `M_oe`, `M_oo` (`SuperMulCoords`); this holds
when the products are combinations of the points (`superMulCoords_of_closure`). Then the coproduct `m^†` cut down by
`Π ⊗ Π` is complete on the points: on an even point it is the combination of the even tensor points `U_a ⊗ U_b` and
of the odd tensor points `ε^*(W_a ⊗ W_b)` with the conjugate coordinates of the product
(`point_adjoint_mul_superProj`), and on an odd point that of the mixed tensor points
(`oddPoint_adjoint_mul_superProj`). The mixed components of an even point and the pure components of an odd point
vanish: they are maps between `𝟙` and `f`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] (d : MonoidalDagger Q) {V f : Q} {m m' : ℕ}
  (U : Fin m → (𝟙_ Q ⟶ V)) (W : Fin m' → (f ⟶ V))

/-- **The projection onto the span of even and odd points**: `Σ U_i^† U_i + Σ W_j^† W_j`. -/
def superProj : V ⟶ V := ∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (W j) ≫ W j

/-- **Orthonormal even and odd points.** -/
structure SuperPointsOrth : Prop where
  /-- The even points are orthonormal. -/
  even : ∀ i j, U j ≫ d.adjoint (U i) = if i = j then 𝟙 _ else 0
  /-- The odd points are orthonormal. -/
  odd : ∀ i j, W j ≫ d.adjoint (W i) = if i = j then 𝟙 _ else 0

/-- **A product with coordinates on even and odd points**: the pairing of the product of two points with a third
point is its coordinate, indexed by `Fin m ⊕ Fin m'` (even points left, odd points right). -/
structure SuperMulCoords (ε : f ⊗ f ≅ 𝟙_ Q) (mul : V ⊗ V ⟶ V)
    (M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ) : Prop where
  /-- The product of two even points. -/
  ee : ∀ a b n, (λ_ (𝟙_ Q)).inv ≫ (U a ⊗ₘ U b) ≫ mul ≫ d.adjoint (U n) = M (.inl a) (.inl b) (.inl n) • 𝟙 _
  /-- The product of an even and an odd point. -/
  eo : ∀ a b n, (λ_ f).inv ≫ (U a ⊗ₘ W b) ≫ mul ≫ d.adjoint (W n) = M (.inl a) (.inr b) (.inr n) • 𝟙 _
  /-- The product of an odd and an even point. -/
  oe : ∀ a b n, (ρ_ f).inv ≫ (W a ⊗ₘ U b) ≫ mul ≫ d.adjoint (W n) = M (.inr a) (.inl b) (.inr n) • 𝟙 _
  /-- The product of two odd points. -/
  oo : ∀ a b n, ε.inv ≫ (W a ⊗ₘ W b) ≫ mul ≫ d.adjoint (U n) = M (.inr a) (.inr b) (.inl n) • 𝟙 _


/-! ## Pairings and isomorphisms -/

/-- A map followed by an isomorphism onto its source with scalar composite is that scalar times the inverse. -/
theorem eq_smul_inv_of_comp_hom {X Y : Q} (g : X ⟶ Y) (e : Y ≅ X) {s : ℂ} (h : g ≫ e.hom = s • 𝟙 X) :
    g = s • e.inv := by
  calc g = (g ≫ e.hom) ≫ e.inv := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]
    _ = s • e.inv := by rw [h, Linear.smul_comp, Category.id_comp]

/-- A map whose composite with an isomorphism vanishes is zero. -/
theorem eq_zero_of_comp_hom {X Y Z : Q} (g : X ⟶ Y) (e : Y ≅ Z) (h : g ≫ e.hom = 0) : g = 0 := by
  calc g = (g ≫ e.hom) ≫ e.inv := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]
    _ = 0 := by rw [h, Limits.zero_comp]

/-- The adjoint of the inverse of an isomorphism whose adjoint is its inverse is the isomorphism. -/
theorem adjoint_inv_of_unitary {X Y : Q} (e : X ≅ Y) (h : d.adjoint e.hom = e.inv) : d.adjoint e.inv = e.hom := by
  rw [← h, d.adjoint_adjoint]

/-- A combination of orthonormal maps paired with one of them is its coefficient. -/
theorem sum_smul_comp_adjoint {X Y : Q} {n : ℕ} (P : Fin n → (X ⟶ Y))
    (h : ∀ i j, P j ≫ d.adjoint (P i) = if i = j then 𝟙 _ else 0) (c : Fin n → ℂ) (k : Fin n) :
    (∑ i, c i • P i) ≫ d.adjoint (P k) = c k • 𝟙 _ := by
  rw [Preadditive.sum_comp, Finset.sum_eq_single k]
  · rw [Linear.smul_comp, h k k, ite_eq_left rfl]
  · intro i _ hi
    rw [Linear.smul_comp, h k i, ite_eq_right (Ne.symm hi), smul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- **The adjoint of a pairing of a product**: the conjugate coordinate. -/
theorem adjoint_pairing {X Y : Q} (e : X ⟶ Y) (x : Y ⟶ V ⊗ V) (mul : V ⊗ V ⟶ V) (p : X ⟶ V) {s : ℂ}
    (h : e ≫ x ≫ mul ≫ d.adjoint p = s • 𝟙 _) :
    p ≫ d.adjoint mul ≫ d.adjoint x ≫ d.adjoint e = star s • 𝟙 _ := by
  have h' := congrArg d.adjoint h
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, map_smulₛₗ, d.adjoint_id,
    starRingEnd_apply] at h'
  simpa only [Category.assoc] using h'

/-! ## The projection onto the points -/

variable {d U W}

/-- **The projection onto the points fixes the even points.** -/
theorem point_superProj (ho : SuperPointsOrth d U W) (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0) (i : Fin m) :
    U i ≫ superProj d U W = U i := by
  rw [superProj, Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_sum]
  have h0 : ∑ j, U i ≫ d.adjoint (W j) ≫ W j = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, hf0 (U i ≫ d.adjoint (W j)), Limits.zero_comp]
  rw [h0, add_zero, Finset.sum_eq_single i]
  · rw [← Category.assoc, ho.even i i, ite_eq_left rfl, Category.id_comp]
  · intro j _ hj
    rw [← Category.assoc, ho.even j i, ite_eq_right hj, Limits.zero_comp]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

include d in
/-- A map from the fermion to the unit is zero when the fermion has no points. -/
theorem eq_zero_of_copoint (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0) {X : Q} (e : X ≅ 𝟙_ Q) (g : f ⟶ X) : g = 0 := by
  have h : g ≫ e.hom = 0 := by
    rw [← d.adjoint_adjoint (g ≫ e.hom), hf0 (d.adjoint (g ≫ e.hom)), map_zero]
  exact eq_zero_of_comp_hom g e h

/-- **The projection onto the points fixes the odd points.** -/
theorem oddPoint_superProj (ho : SuperPointsOrth d U W) (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0) (j : Fin m') :
    W j ≫ superProj d U W = W j := by
  rw [superProj, Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_sum]
  have h0 : ∑ i, W j ≫ d.adjoint (U i) ≫ U i = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [← Category.assoc, eq_zero_of_copoint (d := d) hf0 (Iso.refl _) (W j ≫ d.adjoint (U i)), Limits.zero_comp]
  rw [h0, zero_add, Finset.sum_eq_single j]
  · rw [← Category.assoc, ho.odd j j, ite_eq_left rfl, Category.id_comp]
  · intro i _ hi
    rw [← Category.assoc, ho.odd i j, ite_eq_right hi, Limits.zero_comp]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- A map into a tensor product followed by the tensor of two sums of composites. -/
theorem comp_sum_tensor_sum {X Y Y' Z Z' : Q} {n n' : ℕ} (x : X ⟶ Y ⊗ Y') (A : Fin n → (Y ⟶ Z)) (B : Fin n → (Z ⟶ Y))
    (C : Fin n' → (Y' ⟶ Z')) (D : Fin n' → (Z' ⟶ Y')) :
    x ≫ ((∑ a, A a ≫ B a) ⊗ₘ (∑ b, C b ≫ D b)) = ∑ a, ∑ b, (x ≫ (A a ⊗ₘ C b)) ≫ (B a ⊗ₘ D b) := by
  rw [sum_tensor, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tensor_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← tensorHom_comp_tensorHom, Category.assoc]

variable (d U W) in
/-- **A map into the tensor square cut down by the projection onto the points**: the sum over the four parities of
its pairings with the tensor points. -/
theorem comp_superProj_tensor {X : Q} (x : X ⟶ V ⊗ V) :
    x ≫ (superProj d U W ⊗ₘ superProj d U W) =
      (∑ a, ∑ b, (x ≫ (d.adjoint (U a) ⊗ₘ d.adjoint (U b))) ≫ (U a ⊗ₘ U b) +
        ∑ a, ∑ b, (x ≫ (d.adjoint (U a) ⊗ₘ d.adjoint (W b))) ≫ (U a ⊗ₘ W b)) +
      (∑ a, ∑ b, (x ≫ (d.adjoint (W a) ⊗ₘ d.adjoint (U b))) ≫ (W a ⊗ₘ U b) +
        ∑ a, ∑ b, (x ≫ (d.adjoint (W a) ⊗ₘ d.adjoint (W b))) ≫ (W a ⊗ₘ W b)) := by
  rw [superProj, MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add, MonoidalPreadditive.tensor_add,
    Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add]
  simp only [comp_sum_tensor_sum]

/-! ## The coproduct on the points -/

variable {ε : f ⊗ f ≅ 𝟙_ Q} {mul : V ⊗ V ⟶ V} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}

/-- **Products that are combinations of the points have coordinates on the points.** -/
theorem superMulCoords_of_closure (ho : SuperPointsOrth d U W)
    (hee : ∀ i j, (λ_ (𝟙_ Q)).inv ≫ (U i ⊗ₘ U j) ≫ mul = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
    (heo : ∀ i j, (λ_ f).inv ≫ (U i ⊗ₘ W j) ≫ mul = ∑ k, M (.inl i) (.inr j) (.inr k) • W k)
    (hoe : ∀ i j, (ρ_ f).inv ≫ (W i ⊗ₘ U j) ≫ mul = ∑ k, M (.inr i) (.inl j) (.inr k) • W k)
    (hoo : ∀ i j, ε.inv ≫ (W i ⊗ₘ W j) ≫ mul = ∑ k, M (.inr i) (.inr j) (.inl k) • U k) :
    SuperMulCoords d U W ε mul M where
  ee a b n := by
    have h := congrArg (· ≫ d.adjoint (U n)) (hee a b)
    simp only [Category.assoc] at h
    rw [h, sum_smul_comp_adjoint d U ho.even]
  eo a b n := by
    have h := congrArg (· ≫ d.adjoint (W n)) (heo a b)
    simp only [Category.assoc] at h
    rw [h, sum_smul_comp_adjoint d W ho.odd]
  oe a b n := by
    have h := congrArg (· ≫ d.adjoint (W n)) (hoe a b)
    simp only [Category.assoc] at h
    rw [h, sum_smul_comp_adjoint d W ho.odd]
  oo a b n := by
    have h := congrArg (· ≫ d.adjoint (U n)) (hoo a b)
    simp only [Category.assoc] at h
    rw [h, sum_smul_comp_adjoint d U ho.even]

/-- **The coproduct on an even point is complete on the points** (Lemmas 17.19 and 17.16): cut down by the
projection onto the points it is the combination of the even tensor points `U_a ⊗ U_b` and of the odd tensor points
`ε^*(W_a ⊗ W_b)` with the conjugate coordinates of the product. -/
theorem point_adjoint_mul_superProj (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0) (hε : d.adjoint ε.hom = ε.inv)
    (hM : SuperMulCoords d U W ε mul M) (i : Fin m) :
    U i ≫ d.adjoint mul ≫ (superProj d U W ⊗ₘ superProj d U W) =
      ∑ a, ∑ b, star (M (.inl a) (.inl b) (.inl i)) • ((λ_ (𝟙_ Q)).inv ≫ (U a ⊗ₘ U b)) +
        ∑ a, ∑ b, star (M (.inr a) (.inr b) (.inl i)) • (ε.inv ≫ (W a ⊗ₘ W b)) := by
  rw [← Category.assoc, comp_superProj_tensor d U W]
  have hee : ∀ a b, (U i ≫ d.adjoint mul) ≫ (d.adjoint (U a) ⊗ₘ d.adjoint (U b)) =
      star (M (.inl a) (.inl b) (.inl i)) • (λ_ (𝟙_ Q)).inv := fun a b => by
    refine eq_smul_inv_of_comp_hom _ (λ_ (𝟙_ Q)) ?_
    have h := adjoint_pairing d _ _ mul (U i) (hM.ee a b i)
    rw [SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, adjoint_inv_of_unitary d _ (d.adjoint_leftUnitor _)]
      at h
    simpa only [Category.assoc] using h
  have heo : ∀ a b, (U i ≫ d.adjoint mul) ≫ (d.adjoint (U a) ⊗ₘ d.adjoint (W b)) = 0 := fun a b =>
    eq_zero_of_comp_hom _ (λ_ f) (hf0 _)
  have hoe : ∀ a b, (U i ≫ d.adjoint mul) ≫ (d.adjoint (W a) ⊗ₘ d.adjoint (U b)) = 0 := fun a b =>
    eq_zero_of_comp_hom _ (ρ_ f) (hf0 _)
  have hoo : ∀ a b, (U i ≫ d.adjoint mul) ≫ (d.adjoint (W a) ⊗ₘ d.adjoint (W b)) =
      star (M (.inr a) (.inr b) (.inl i)) • ε.inv := fun a b => by
    refine eq_smul_inv_of_comp_hom _ ε ?_
    have h := adjoint_pairing d _ _ mul (U i) (hM.oo a b i)
    rw [SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, adjoint_inv_of_unitary d _ hε] at h
    simpa only [Category.assoc] using h
  simp only [hee, heo, hoe, hoo, Limits.zero_comp, Finset.sum_const_zero, add_zero, zero_add,
    Linear.smul_comp]

/-- **The coproduct on an odd point is complete on the points** (Lemmas 17.19 and 17.16): cut down by the
projection onto the points it is the combination of the mixed tensor points `U_a ⊗ W_b` and `W_a ⊗ U_b` with the
conjugate coordinates of the product. -/
theorem oddPoint_adjoint_mul_superProj (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0) (hM : SuperMulCoords d U W ε mul M)
    (j : Fin m') :
    W j ≫ d.adjoint mul ≫ (superProj d U W ⊗ₘ superProj d U W) =
      ∑ a, ∑ b, star (M (.inl a) (.inr b) (.inr j)) • ((λ_ f).inv ≫ (U a ⊗ₘ W b)) +
        ∑ a, ∑ b, star (M (.inr a) (.inl b) (.inr j)) • ((ρ_ f).inv ≫ (W a ⊗ₘ U b)) := by
  rw [← Category.assoc, comp_superProj_tensor d U W]
  have hee : ∀ a b, (W j ≫ d.adjoint mul) ≫ (d.adjoint (U a) ⊗ₘ d.adjoint (U b)) = 0 := fun a b =>
    eq_zero_of_copoint (d := d) hf0 (λ_ (𝟙_ Q)) _
  have heo : ∀ a b, (W j ≫ d.adjoint mul) ≫ (d.adjoint (U a) ⊗ₘ d.adjoint (W b)) =
      star (M (.inl a) (.inr b) (.inr j)) • (λ_ f).inv := fun a b => by
    refine eq_smul_inv_of_comp_hom _ (λ_ f) ?_
    have h := adjoint_pairing d _ _ mul (W j) (hM.eo a b j)
    rw [SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, adjoint_inv_of_unitary d _ (d.adjoint_leftUnitor _)]
      at h
    simpa only [Category.assoc] using h
  have hoe : ∀ a b, (W j ≫ d.adjoint mul) ≫ (d.adjoint (W a) ⊗ₘ d.adjoint (U b)) =
      star (M (.inr a) (.inl b) (.inr j)) • (ρ_ f).inv := fun a b => by
    refine eq_smul_inv_of_comp_hom _ (ρ_ f) ?_
    have h := adjoint_pairing d _ _ mul (W j) (hM.oe a b j)
    rw [SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, adjoint_inv_of_unitary d _ (d.adjoint_rightUnitor _)]
      at h
    simpa only [Category.assoc] using h
  have hoo : ∀ a b, (W j ≫ d.adjoint mul) ≫ (d.adjoint (W a) ⊗ₘ d.adjoint (W b)) = 0 := fun a b =>
    eq_zero_of_comp_hom _ ε (eq_zero_of_copoint (d := d) hf0 (Iso.refl _) _)
  simp only [hee, heo, hoe, hoo, Limits.zero_comp, Finset.sum_const_zero, add_zero, zero_add,
    Linear.smul_comp]

/-- **The cup of the unit is complete on the points**: for a unit with even coordinates `e`, the unit followed by the
coproduct cut down by the projection onto the points is the combination of the even and odd tensor points with the
cup coordinates `Σ_i e_i M̄(a, b, i)`. -/
theorem unit_adjoint_mul_superProj (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0) (hε : d.adjoint ε.hom = ε.inv)
    (hM : SuperMulCoords d U W ε mul M) {η : 𝟙_ Q ⟶ V} (e : Fin m → ℂ) (hη : η = ∑ i, e i • U i) :
    η ≫ d.adjoint mul ≫ (superProj d U W ⊗ₘ superProj d U W) =
      ∑ a, ∑ b, (∑ i, e i * star (M (.inl a) (.inl b) (.inl i))) • ((λ_ (𝟙_ Q)).inv ≫ (U a ⊗ₘ U b)) +
        ∑ a, ∑ b, (∑ i, e i * star (M (.inr a) (.inr b) (.inl i))) • (ε.inv ≫ (W a ⊗ₘ W b)) := by
  rw [hη, Preadditive.sum_comp]
  simp only [Linear.smul_comp, point_adjoint_mul_superProj hf0 hε hM, smul_add, Finset.smul_sum, smul_smul,
    Finset.sum_add_distrib, Finset.sum_smul]
  rw [Finset.sum_comm (f := fun i a => ∑ b, (e i * star (M (.inl a) (.inl b) (.inl i))) •
      ((λ_ (𝟙_ Q)).inv ≫ (U a ⊗ₘ U b))),
    Finset.sum_comm (f := fun i a => ∑ b, (e i * star (M (.inr a) (.inr b) (.inl i))) • (ε.inv ≫ (W a ⊗ₘ W b)))]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- **Orthonormality in the scalar form**: points whose pairings are `δ • 1` are orthonormal. -/
theorem superPointsOrth_of_smul (hU : ∀ i i', U i' ≫ d.adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hW : ∀ j j', W j' ≫ d.adjoint (W j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _) : SuperPointsOrth d U W where
  even i j := by
    rw [hU i j]
    split_ifs <;> simp
  odd i j := by
    rw [hW i j]
    split_ifs <;> simp

end SymPlGH.Evaluation.Symmetric
