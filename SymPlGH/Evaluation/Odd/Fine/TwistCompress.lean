module

public import SymPlGH.Evaluation.Odd.Fine.HostFrobenius
public import SymPlGH.Evaluation.Symmetric.SeparabilityCarriage

/-!
# Twisted products and separability projections restricted along isometries (Section 15)

Lemma 15.16 (the vacuum `A_0 ⊗_τ D_0` inside the host `P_t ⊗_τ P_f`), Lemma 15.17 (the projection
onto the crossed commutant, made of the separability tensor, the two actions and the
passage).

* `twist_incl`: the middle exchange through a crossing `τ`, preceded by inclusions `i ⊗ j` on both letters, is the
  middle exchange through the compressed crossing `(j ⊗ i) τ (i' ⊗ j')` followed by the inclusions, when the crossing
  keeps the ranges `i' i`, `j' j`;
* `twistedMul_incl`: the same for the twisted product: the twisted product of two products, compressed, is the
  twisted product of the compressed products through the compressed crossing;
* `lambdaShape_incl`: **the separability projection formed with a passage, written on an object `H` with the
  vacuum `E = ι^* ι` of an isometry `ι : R → H`, restricts along `ι`** to the separability projection of the compressed
  product and unit with the compressed passage, when the passage carries `ι ⊗ ι` and the product of two vacuum vectors
  lies in the vacuum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The middle exchange restricted along two inclusions**: `((i ⊗ j) ⊗ (i ⊗ j)) twist τ = twist τ₀ ((i ⊗ i) ⊗
(j ⊗ j))` for the compressed crossing `τ₀ = (j ⊗ i) τ (i' ⊗ j')`, when `τ` keeps the ranges `i' i`, `j' j`. -/
theorem twist_incl {A A' B B' : C} (i : A ⟶ A') (j : B ⟶ B') (i' : A' ⟶ A) (j' : B' ⟶ B) (τ : B' ⊗ A' ⟶ A' ⊗ B')
    (hτ : (j ⊗ₘ i) ≫ τ ≫ ((i' ≫ i) ⊗ₘ (j' ≫ j)) = (j ⊗ₘ i) ≫ τ) :
    ((i ⊗ₘ j) ⊗ₘ (i ⊗ₘ j)) ≫ twist A' B' τ =
      twist A B ((j ⊗ₘ i) ≫ τ ≫ (i' ⊗ₘ j')) ≫ ((i ⊗ₘ i) ⊗ₘ (j ⊗ₘ j)) := by
  have key : ((j ⊗ₘ i) ≫ τ ≫ (i' ⊗ₘ j')) ≫ (i ⊗ₘ j) = (j ⊗ₘ i) ≫ τ := by
    rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, hτ]
  have inner : (j ⊗ₘ (i ⊗ₘ j)) ≫ (α_ B' A' B').inv ≫ (τ ⊗ₘ 𝟙 B') ≫ (α_ A' B' B').hom =
      ((α_ B A B).inv ≫ (((j ⊗ₘ i) ≫ τ ≫ (i' ⊗ₘ j')) ⊗ₘ 𝟙 B) ≫ (α_ A B B).hom) ≫ (i ⊗ₘ (j ⊗ₘ j)) := by
    calc (j ⊗ₘ (i ⊗ₘ j)) ≫ (α_ B' A' B').inv ≫ (τ ⊗ₘ 𝟙 B') ≫ (α_ A' B' B').hom
        = (α_ B A B).inv ≫ (((j ⊗ₘ i) ⊗ₘ j) ≫ (τ ⊗ₘ 𝟙 B')) ≫ (α_ A' B' B').hom := by
          rw [← Category.assoc, associator_inv_naturality]; simp only [Category.assoc]
      _ = (α_ B A B).inv ≫ ((((j ⊗ₘ i) ≫ τ ≫ (i' ⊗ₘ j')) ⊗ₘ 𝟙 B) ≫ ((i ⊗ₘ j) ⊗ₘ j)) ≫ (α_ A' B' B').hom := by
          rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, key, Category.comp_id, Category.id_comp]
      _ = _ := by
          rw [Category.assoc, associator_naturality]; simp only [Category.assoc]
  unfold twist
  calc ((i ⊗ₘ j) ⊗ₘ (i ⊗ₘ j)) ≫ (α_ A' B' (A' ⊗ B')).hom ≫
        (𝟙 A' ⊗ₘ ((α_ B' A' B').inv ≫ (τ ⊗ₘ 𝟙 B') ≫ (α_ A' B' B').hom)) ≫ (α_ A' A' (B' ⊗ B')).inv
      = (α_ A B (A ⊗ B)).hom ≫ ((i ⊗ₘ (j ⊗ₘ (i ⊗ₘ j))) ≫
          (𝟙 A' ⊗ₘ ((α_ B' A' B').inv ≫ (τ ⊗ₘ 𝟙 B') ≫ (α_ A' B' B').hom))) ≫ (α_ A' A' (B' ⊗ B')).inv := by
        rw [← Category.assoc, associator_naturality]; simp only [Category.assoc]
    _ = (α_ A B (A ⊗ B)).hom ≫ (i ⊗ₘ (((α_ B A B).inv ≫ (((j ⊗ₘ i) ≫ τ ≫ (i' ⊗ₘ j')) ⊗ₘ 𝟙 B) ≫
          (α_ A B B).hom) ≫ (i ⊗ₘ (j ⊗ₘ j)))) ≫ (α_ A' A' (B' ⊗ B')).inv := by
        rw [tensorHom_comp_tensorHom, Category.comp_id, inner]
    _ = (α_ A B (A ⊗ B)).hom ≫ (𝟙 A ⊗ₘ ((α_ B A B).inv ≫ (((j ⊗ₘ i) ≫ τ ≫ (i' ⊗ₘ j')) ⊗ₘ 𝟙 B) ≫
          (α_ A B B).hom)) ≫ ((i ⊗ₘ (i ⊗ₘ (j ⊗ₘ j))) ≫ (α_ A' A' (B' ⊗ B')).inv) := by
        rw [← Category.assoc (𝟙 A ⊗ₘ _), tensorHom_comp_tensorHom, Category.id_comp]
    _ = _ := by
        rw [associator_inv_naturality]; simp only [Category.assoc]

/-- **The twisted product restricted along two inclusions** is the twisted product of the compressed products
through the compressed crossing. -/
theorem twistedMul_incl {A A' B B' : C} (i : A ⟶ A') (j : B ⟶ B') (i' : A' ⟶ A) (j' : B' ⟶ B)
    (τ : B' ⊗ A' ⟶ A' ⊗ B') (mA : A' ⊗ A' ⟶ A') (mB : B' ⊗ B' ⟶ B')
    (hτ : (j ⊗ₘ i) ≫ τ ≫ ((i' ≫ i) ⊗ₘ (j' ≫ j)) = (j ⊗ₘ i) ≫ τ) :
    ((i ⊗ₘ j) ⊗ₘ (i ⊗ₘ j)) ≫ (twist A' B' τ ≫ (mA ⊗ₘ mB)) ≫ (i' ⊗ₘ j') =
      twist A B ((j ⊗ₘ i) ≫ τ ≫ (i' ⊗ₘ j')) ≫ (((i ⊗ₘ i) ≫ mA ≫ i') ⊗ₘ ((j ⊗ₘ j) ≫ mB ≫ j')) := by
  rw [← Category.assoc, ← Category.assoc, twist_incl i j i' j' τ hτ]
  simp only [Category.assoc, tensorHom_comp_tensorHom]

/-- **A crossing passing two projections keeps their tensor product on their ranges**: if `τ` passes `E_j` on its
passing letter and `E_i` on its passed letter, and `j E_j = j`, `i E_i = i`, then `(j ⊗ i) τ (E_i ⊗ E_j) = (j ⊗ i) τ`.
    -/
theorem cross_keep {A A' B B' : C} (i : A ⟶ A') (j : B ⟶ B') (Ei : A' ⟶ A') (Ej : B' ⟶ B') (τ : B' ⊗ A' ⟶ A' ⊗ B')
    (hL : (Ej ▷ A') ≫ τ = τ ≫ (A' ◁ Ej)) (hR : (B' ◁ Ei) ≫ τ = τ ≫ (Ei ▷ B')) (hi : i ≫ Ei = i) (hj : j ≫ Ej = j) :
    (j ⊗ₘ i) ≫ τ ≫ (Ei ⊗ₘ Ej) = (j ⊗ₘ i) ≫ τ := by
  calc (j ⊗ₘ i) ≫ τ ≫ (Ei ⊗ₘ Ej) = (j ⊗ₘ i) ≫ (τ ≫ (Ei ▷ B')) ≫ (A' ◁ Ej) := by
        rw [MonoidalCategory.tensorHom_def Ei Ej]; simp only [Category.assoc]
    _ = (j ⊗ₘ i) ≫ (B' ◁ Ei) ≫ ((Ej ▷ A') ≫ τ) := by rw [← hR, Category.assoc, ← hL]
    _ = ((j ≫ Ej) ⊗ₘ (i ≫ Ei)) ≫ τ := by
        rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom,
          ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.comp_id]
    _ = (j ⊗ₘ i) ≫ τ := by rw [hi, hj]

/-- **The inclusion carries a passage of the larger object compressed on the passing side**: for `ι ι^* = 1` and
`(U ◁ ι) p = s (ι ▷ U)`, `(ι ⊗ ι) (ι^* ▷ H) p (H ◁ ι) = s (ι ⊗ ι)`. -/
theorem incl_conj_passage {U H : C} (ι : U ⟶ H) (ι' : H ⟶ U) (hι : ι ≫ ι' = 𝟙 U) (p : U ⊗ H ⟶ H ⊗ U)
    (s : U ⊗ U ⟶ U ⊗ U) (hp : (U ◁ ι) ≫ p = s ≫ (ι ▷ U)) :
    (ι ⊗ₘ ι) ≫ (ι' ▷ H) ≫ p ≫ (H ◁ ι) = s ≫ (ι ⊗ₘ ι) := by
  rw [← Category.assoc, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, hι, Category.comp_id,
    MonoidalCategory.id_tensorHom, ← Category.assoc, hp, Category.assoc, ← MonoidalCategory.tensorHom_def]

/-- The product of a closed range keeps its range on the range of an isometry onto it: from
`(E ⊗ 1) m E = (E ⊗ E) m` and `i E = i`, `(i ⊗ i) m E = (i ⊗ i) m`. -/
theorem incl_mul_closed {A A' : C} (i : A ⟶ A') (E : A' ⟶ A') (m : A' ⊗ A' ⟶ A') (hi : i ≫ E = i)
    (hcl : (E ⊗ₘ 𝟙 A') ≫ m ≫ E = (E ⊗ₘ E) ≫ m) : (i ⊗ₘ i) ≫ m ≫ E = (i ⊗ₘ i) ≫ m := by
  have h1 : (i ⊗ₘ i) = (i ⊗ₘ i) ≫ (E ⊗ₘ 𝟙 A') := by rw [tensorHom_comp_tensorHom, hi, Category.comp_id]
  have h2 : (i ⊗ₘ i) = (i ⊗ₘ i) ≫ (E ⊗ₘ E) := by rw [tensorHom_comp_tensorHom, hi]
  rw [h1, Category.assoc, hcl, ← Category.assoc, ← h2, ← h1]

/-- The twisted product of two closed ranges, compressed by isometries onto them, keeps the tensor product of the
ranges. -/
theorem twistedMul_incl_closed {A A' B B' : C} (i : A ⟶ A') (j : B ⟶ B') (i' : A' ⟶ A) (j' : B' ⟶ B)
    (τ : B' ⊗ A' ⟶ A' ⊗ B') (mA : A' ⊗ A' ⟶ A') (mB : B' ⊗ B' ⟶ B')
    (hτ : (j ⊗ₘ i) ≫ τ ≫ ((i' ≫ i) ⊗ₘ (j' ≫ j)) = (j ⊗ₘ i) ≫ τ)
    (hA : (i ⊗ₘ i) ≫ mA ≫ (i' ≫ i) = (i ⊗ₘ i) ≫ mA) (hB : (j ⊗ₘ j) ≫ mB ≫ (j' ≫ j) = (j ⊗ₘ j) ≫ mB) :
    ((i ⊗ₘ j) ⊗ₘ (i ⊗ₘ j)) ≫ (twist A' B' τ ≫ (mA ⊗ₘ mB)) ≫ ((i' ≫ i) ⊗ₘ (j' ≫ j)) =
      ((i ⊗ₘ j) ⊗ₘ (i ⊗ₘ j)) ≫ (twist A' B' τ ≫ (mA ⊗ₘ mB)) := by
  simp only [Category.assoc]
  rw [← Category.assoc ((i ⊗ₘ j) ⊗ₘ (i ⊗ₘ j)) (twist A' B' τ), twist_incl i j i' j' τ hτ]
  simp only [Category.assoc, tensorHom_comp_tensorHom, hA, hB]
  rw [← Category.assoc ((i ⊗ₘ j) ⊗ₘ (i ⊗ₘ j)) (twist A' B' τ), twist_incl i j i' j' τ hτ]
  simp only [Category.assoc, tensorHom_comp_tensorHom]
variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- **The separability projection with a passage restricts along an isometry** (Lemma 15.17): for `ι : R → H` with
`ι ι^* = 1`, vacuum `E = ι^* ι`, a passage `v` of `H` carrying `ι ⊗ ι` as `s`, and a product `m` with
`(ι ⊗ ι) m E = (ι ⊗ ι) m`, the shape `(e ⊗ 1) m (1 ⊗ (v (1 ⊗ e) m))` after the separability tensor `η e m^* (e ⊗ e)`
restricts along `ι` to `sepMorW` of the compressed product `(ι ⊗ ι) m ι^*`, the compressed unit `η ι^*` and `s`. -/
theorem lambdaShape_incl {R H : C} (ι : R ⟶ H) (hι : ι ≫ d.adjoint ι = 𝟙 R) (E : H ⟶ H)
    (hE : d.adjoint ι ≫ ι = E) (η : 𝟙_ C ⟶ H) (m : H ⊗ H ⟶ H)
    (v : H ⊗ H ⟶ H ⊗ H) (s : R ⊗ R ⟶ R ⊗ R) (hs : (ι ⊗ₘ ι) ≫ v = s ≫ (ι ⊗ₘ ι))
    (hcl : (ι ⊗ₘ ι) ≫ m ≫ E = (ι ⊗ₘ ι) ≫ m) :
    ι ≫ ((λ_ H).inv ≫ ((η ≫ E ≫ d.adjoint m ≫ (E ⊗ₘ E)) ▷ H) ≫
        (α_ H H H).hom ≫ (H ◁ (v ≫ (H ◁ E) ≫ m)) ≫ (E ▷ H) ≫ m) =
      SymPlGH.Evaluation.Symmetric.sepMorW d ((ι ⊗ₘ ι) ≫ m ≫ d.adjoint ι) (η ≫ d.adjoint ι) s ≫ ι := by
  subst hE
  have hιE : ι ≫ d.adjoint ι ≫ ι = ι := by rw [← Category.assoc, hι, Category.id_comp]
  have hΔ : η ≫ (d.adjoint ι ≫ ι) ≫ d.adjoint m ≫ ((d.adjoint ι ≫ ι) ⊗ₘ (d.adjoint ι ≫ ι)) =
      ((η ≫ d.adjoint ι) ≫ d.adjoint ((ι ⊗ₘ ι) ≫ m ≫ d.adjoint ι)) ≫ (ι ⊗ₘ ι) := by
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, adjoint_tensorHom' (D := d)]
    simp only [Category.assoc, tensorHom_comp_tensorHom]
  have hm1 : (ι ⊗ₘ ι) ≫ m = ((ι ⊗ₘ ι) ≫ m ≫ d.adjoint ι) ≫ ι := by
    rw [Category.assoc, Category.assoc, hcl]
  have hv : (ι ⊗ₘ ι) ≫ v ≫ (H ◁ (d.adjoint ι ≫ ι)) ≫ m = s ≫ ((ι ⊗ₘ ι) ≫ m ≫ d.adjoint ι) ≫ ι := by
    rw [← Category.assoc, hs, Category.assoc, ← MonoidalCategory.id_tensorHom, ← Category.assoc (ι ⊗ₘ ι),
      tensorHom_comp_tensorHom, Category.comp_id, hιE, hm1]
  have hE : (ι ⊗ₘ ι) ≫ ((d.adjoint ι ≫ ι) ▷ H) ≫ m = ((ι ⊗ₘ ι) ≫ m ≫ d.adjoint ι) ≫ ι := by
    rw [← MonoidalCategory.tensorHom_id, ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, hιE, hm1]
  rw [hΔ]
  unfold SymPlGH.Evaluation.Symmetric.sepMorW
  set m₀ := (ι ⊗ₘ ι) ≫ m ≫ d.adjoint ι with hm₀
  set Δ₀ := (η ≫ d.adjoint ι) ≫ d.adjoint m₀ with hΔ₀
  set g := v ≫ (H ◁ (d.adjoint ι ≫ ι)) ≫ m with hg
  have e1 : ι ≫ (λ_ H).inv ≫ ((Δ₀ ≫ (ι ⊗ₘ ι)) ▷ H) = (λ_ R).inv ≫ (Δ₀ ▷ R) ≫ ((ι ⊗ₘ ι) ⊗ₘ ι) := by
    rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, whisker_exchange,
      MonoidalCategory.comp_whiskerRight, Category.assoc, ← MonoidalCategory.tensorHom_def]
  have e2 : ((ι ⊗ₘ ι) ⊗ₘ ι) ≫ (α_ H H H).hom ≫ (H ◁ g) = (α_ R R R).hom ≫ (R ◁ (s ≫ m₀)) ≫ (ι ⊗ₘ ι) := by
    rw [← Category.assoc, associator_naturality, Category.assoc, ← MonoidalCategory.id_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, hg, hv, ← Category.assoc s, ← Category.id_comp ι,
      ← tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom, Category.id_comp]
  calc ι ≫ (λ_ H).inv ≫ ((Δ₀ ≫ (ι ⊗ₘ ι)) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ g) ≫ ((d.adjoint ι ≫ ι) ▷ H) ≫ m
      = (ι ≫ (λ_ H).inv ≫ ((Δ₀ ≫ (ι ⊗ₘ ι)) ▷ H)) ≫ (α_ H H H).hom ≫ (H ◁ g) ≫ ((d.adjoint ι ≫ ι) ▷ H) ≫ m := by
        simp only [Category.assoc]
    _ = (λ_ R).inv ≫ (Δ₀ ▷ R) ≫ (((ι ⊗ₘ ι) ⊗ₘ ι) ≫ (α_ H H H).hom ≫ (H ◁ g)) ≫ ((d.adjoint ι ≫ ι) ▷ H) ≫ m := by
        rw [e1]; simp only [Category.assoc]
    _ = (λ_ R).inv ≫ (Δ₀ ▷ R) ≫ (α_ R R R).hom ≫ (R ◁ (s ≫ m₀)) ≫ ((ι ⊗ₘ ι) ≫ ((d.adjoint ι ≫ ι) ▷ H) ≫ m) := by
        rw [e2]; simp only [Category.assoc]
    _ = _ := by rw [hE]; simp only [Category.assoc]


/-- The tensor product of two isometries is an isometry. -/
theorem tensorIncl_iso {A A' B B' : C} {i : A ⟶ A'} {j : B ⟶ B'} (hi : i ≫ d.adjoint i = 𝟙 A)
    (hj : j ≫ d.adjoint j = 𝟙 B) : (i ⊗ₘ j) ≫ d.adjoint (i ⊗ₘ j) = 𝟙 _ := by
  rw [adjoint_tensorHom' (D := d), tensorHom_comp_tensorHom, hi, hj, MonoidalCategory.id_tensorHom_id]

/-- The range projection of a tensor product of two maps is the tensor product of their range projections. -/
theorem tensorIncl_proj {A A' B B' : C} (i : A ⟶ A') (j : B ⟶ B') :
    d.adjoint (i ⊗ₘ j) ≫ (i ⊗ₘ j) = (d.adjoint i ≫ i) ⊗ₘ (d.adjoint j ≫ j) := by
  rw [adjoint_tensorHom' (D := d), tensorHom_comp_tensorHom]

/-- **The twisted product compressed along a tensor product of two maps**, with the adjoint of the tensor product. -/
theorem twistedMul_incl' {A A' B B' : C} (i : A ⟶ A') (j : B ⟶ B') (τ : B' ⊗ A' ⟶ A' ⊗ B') (mA : A' ⊗ A' ⟶ A')
    (mB : B' ⊗ B' ⟶ B')
    (hτ : (j ⊗ₘ i) ≫ τ ≫ ((d.adjoint i ≫ i) ⊗ₘ (d.adjoint j ≫ j)) = (j ⊗ₘ i) ≫ τ) :
    ((i ⊗ₘ j) ⊗ₘ (i ⊗ₘ j)) ≫ (twist A' B' τ ≫ (mA ⊗ₘ mB)) ≫ d.adjoint (i ⊗ₘ j) =
      twist A B ((j ⊗ₘ i) ≫ τ ≫ (d.adjoint i ⊗ₘ d.adjoint j)) ≫
        (((i ⊗ₘ i) ≫ mA ≫ d.adjoint i) ⊗ₘ ((j ⊗ₘ j) ≫ mB ≫ d.adjoint j)) := by
  rw [adjoint_tensorHom' (D := d)]
  exact twistedMul_incl i j (d.adjoint i) (d.adjoint j) τ mA mB hτ

/-- The twisted unit compressed along a tensor product of two maps. -/
theorem twistedUnit_incl {A A' B B' : C} (i : A ⟶ A') (j : B ⟶ B') (ηA : 𝟙_ C ⟶ A') (ηB : 𝟙_ C ⟶ B') :
    ((λ_ (𝟙_ C)).inv ≫ (ηA ⊗ₘ ηB)) ≫ d.adjoint (i ⊗ₘ j) =
      (λ_ (𝟙_ C)).inv ≫ ((ηA ≫ d.adjoint i) ⊗ₘ (ηB ≫ d.adjoint j)) := by
  rw [adjoint_tensorHom' (D := d), Category.assoc, tensorHom_comp_tensorHom]



/-- **The scaled separability shape restricted along an isometry**: with the product and the unit of `R` multiples
`k`, `k'` of the compressed product and unit, and `k' k̄ k k = c`, `ι (c • shape) = sepMorW(m_R, η_R, s) ι`. -/
theorem lambdaShape_incl_scaled {R H : C} (ι : R ⟶ H) (hι : ι ≫ d.adjoint ι = 𝟙 R) (E : H ⟶ H)
    (hE : d.adjoint ι ≫ ι = E) (η : 𝟙_ C ⟶ H) (m : H ⊗ H ⟶ H)
    (v : H ⊗ H ⟶ H ⊗ H) (s : R ⊗ R ⟶ R ⊗ R) (hs : (ι ⊗ₘ ι) ≫ v = s ≫ (ι ⊗ₘ ι))
    (hcl : (ι ⊗ₘ ι) ≫ m ≫ E = (ι ⊗ₘ ι) ≫ m) (c k k' : ℂ) (mR : R ⊗ R ⟶ R) (ηR : 𝟙_ C ⟶ R)
    (hm : mR = k • ((ι ⊗ₘ ι) ≫ m ≫ d.adjoint ι)) (hη : ηR = k' • (η ≫ d.adjoint ι))
    (hc : k' * (starRingEnd ℂ) k * k * k = c) :
    ι ≫ (c • ((λ_ H).inv ≫ ((η ≫ E ≫ d.adjoint m ≫ (E ⊗ₘ E)) ▷ H) ≫
        (α_ H H H).hom ≫ (H ◁ (v ≫ (H ◁ E) ≫ m)) ≫ (E ▷ H) ≫ m)) =
      SymPlGH.Evaluation.Symmetric.sepMorW d mR ηR s ≫ ι := by
  rw [hm, hη, Chains.sepMorW_smul_smul, hc, Linear.comp_smul, Linear.smul_comp,
    lambdaShape_incl d ι hι E hE η m v s hs hcl]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A map intertwined along an isometry is recovered by conjugation: `ι L = Λ ι` gives `ι L ι^* = Λ`. -/
theorem conj_of_intertwine {R H : C} (ι : R ⟶ H) (hι : ι ≫ d.adjoint ι = 𝟙 R) (L : H ⟶ H) (Λ : R ⟶ R)
    (h : ι ≫ L = Λ ≫ ι) : ι ≫ L ≫ d.adjoint ι = Λ := by
  rw [← Category.assoc, h, Category.assoc, hι, Category.comp_id]

end SymPlGH.Evaluation.Odd.Fine
