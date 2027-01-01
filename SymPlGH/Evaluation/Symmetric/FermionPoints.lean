module

public import SymPlGH.Literature.CompactOpeningOrbitIdeal
public import SymPlGH.Literature.CompactOpeningMorphismCompletion
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Points of an object with self-passage `-1`

See Lemma 17.16 and Section 17: naturality of `c_(f,-)` for `g` gives `c_(f,f) (I_f ⊗ g) = (g ⊗ I_f) c_(f,1)`, and
`c_(f,f) = -1`, `c_(f,1) = I`, so `g ⊗ I_f = -(I_f ⊗ g)`; naturality gives `c_(f,1) (I_f ⊗ e) = (e ⊗ I_f) c_(f,1)`, so
`I_f ⊗ e = e ⊗ I_f` under the unit constraints.
Let `Z` carry a half-braiding `c`. Its value at the unit is the composite of the unitors (`halfBraiding_unit`), so the
left and right actions of the endomorphisms of the unit on `Z` agree (`halfBraiding_unitEnd`). If an idempotent `p`
of `Z` has self-passage `-1`, `(p ⊗ p) c_(Z,Z) = -(p ⊗ p)`, every point `u : 𝟙 → Z` of its range has vanishing
tensor square (`halfBraiding_point_tensor_eq_zero`): both orders of `u ⊗ u` pass through `c`, once with the sign and
once through the unitors. In a C⋆ category a point with vanishing tensor square is zero
(`eq_zero_of_tensor_self_eq_zero`): `(u ⊗ u)(u ⊗ u)^† = (u u^†) ⊗ (u u^†)` is the square of the self-adjoint
`u u^†` in the commutative algebra of the unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The value of a half-braiding at the unit is the composite of the unitors.** -/
theorem halfBraiding_unit {T : C} (b : HalfBraiding T) : (b.β (𝟙_ C)).hom = (ρ_ T).hom ≫ (λ_ T).inv := by
  let p := (b.β (𝟙_ C)).hom
  have law : p = (T ◁ (λ_ (𝟙_ C)).inv) ≫ (b.β ((𝟙_ C) ⊗ (𝟙_ C))).hom ≫ (λ_ (𝟙_ C)).hom ▷ T := by
    rw [← b.naturality, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  have repeated : p = p ≫ (λ_ T).hom ≫ (ρ_ T).inv ≫ p := by
    refine law.trans ?_
    rw [b.monoidal]
    dsimp only [p]
    monoidal
  have equal : (λ_ T).hom ≫ (ρ_ T).inv ≫ p = 𝟙 _ :=
    (cancel_epi p).mp (by simpa only [Category.comp_id] using repeated.symm)
  apply (cancel_epi ((λ_ T).hom ≫ (ρ_ T).inv)).mp
  rw [Category.assoc, equal]
  simp

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **A half-braiding identifies the left and right actions of the endomorphisms of the unit** (Section 17). -/
theorem halfBraiding_unitEnd {T : C} (b : HalfBraiding T) (e : 𝟙_ C ⟶ 𝟙_ C) :
    leftUnitEnd T e = rightUnitEnd T e := by
  have h := b.naturality e
  rw [halfBraiding_unit] at h
  have h' := congrArg (fun k => (ρ_ T).inv ≫ k ≫ (λ_ T).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] at h'
  exact h'.symm

/-- The tensor product of two endomorphisms of the unit is their composite. -/
theorem unitEnd_tensor (a b : 𝟙_ C ⟶ 𝟙_ C) :
    a ⊗ₘ b = (λ_ (𝟙_ C)).hom ≫ (a ≫ b) ≫ (λ_ (𝟙_ C)).inv := by
  have hl : 𝟙_ C ◁ b = (λ_ (𝟙_ C)).hom ≫ b ≫ (λ_ (𝟙_ C)).inv := by
    rw [← leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  have hr : a ▷ 𝟙_ C = (λ_ (𝟙_ C)).hom ≫ a ≫ (λ_ (𝟙_ C)).inv := by
    rw [unitors_equal, unitors_inv_equal, ← rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [tensorHom_def, hl, hr]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **A point of a summand with self-passage `-1` has vanishing tensor square** (Lemma 17.16). -/
theorem halfBraiding_point_tensor_eq_zero {Z : C} (b : HalfBraiding Z) {p : Z ⟶ Z}
    (sign : (p ⊗ₘ p) ≫ (b.β Z).hom = -(p ⊗ₘ p)) {u : 𝟙_ C ⟶ Z} (hu : u ≫ p = u) : u ⊗ₘ u = 0 := by
  have nat := b.naturality u
  rw [halfBraiding_unit] at nat
  have key : (u ⊗ₘ u) ≫ (b.β Z).hom = u ⊗ₘ u := by
    calc (u ⊗ₘ u) ≫ (b.β Z).hom = (u ▷ 𝟙_ C) ≫ (Z ◁ u) ≫ (b.β Z).hom := by
          rw [tensorHom_def, Category.assoc]
      _ = (u ▷ 𝟙_ C) ≫ (ρ_ Z).hom ≫ (λ_ Z).inv ≫ (u ▷ Z) := by
          rw [nat]
          simp only [Category.assoc]
      _ = (ρ_ (𝟙_ C)).hom ≫ u ≫ (λ_ Z).inv ≫ (u ▷ Z) := by
          rw [rightUnitor_naturality_assoc]
      _ = (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ u) ≫ (u ▷ Z) := by
          rw [← unitors_equal, leftUnitor_inv_naturality_assoc]
      _ = u ⊗ₘ u := by
          rw [Iso.hom_inv_id_assoc, tensorHom_def']
  have hpp : u ⊗ₘ u = (u ⊗ₘ u) ≫ (p ⊗ₘ p) := by
    rw [tensorHom_comp_tensorHom, hu]
  have neg : u ⊗ₘ u = -(u ⊗ₘ u) := by
    calc u ⊗ₘ u = (u ⊗ₘ u) ≫ (b.β Z).hom := key.symm
      _ = (u ⊗ₘ u) ≫ (p ⊗ₘ p) ≫ (b.β Z).hom := by
          rw [← Category.assoc, ← hpp]
      _ = -(u ⊗ₘ u) := by
          rw [sign, Preadditive.comp_neg, ← hpp]
  have two : (2 : ℂ) • (u ⊗ₘ u) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [neg]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp two).resolve_left two_ne_zero

variable (D : MonoidalDagger C) (N : SymPlGH.ComplexDagger.CStarNorm D.toComplexDagger)

include N in
/-- **In a C⋆ category a point whose tensor square vanishes is zero.** -/
theorem eq_zero_of_tensor_self_eq_zero {Z : C} {u : 𝟙_ C ⟶ Z} (h : u ⊗ₘ u = 0) : u = 0 := by
  have hsq : (u ≫ D.adjoint u) ⊗ₘ (u ≫ D.adjoint u) = 0 := by
    rw [← tensorHom_comp_tensorHom, h, Limits.zero_comp]
  have haa : (u ≫ D.adjoint u) ≫ (u ≫ D.adjoint u) = 0 := by
    rw [unitEnd_tensor] at hsq
    have e := congrArg (fun k => (λ_ (𝟙_ C)).inv ≫ k ≫ (λ_ (𝟙_ C)).hom) hsq
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc, Limits.zero_comp,
      Limits.comp_zero] using e
  have hself : D.adjoint (u ≫ D.adjoint u) = u ≫ D.adjoint u := by
    rw [D.adjoint_comp, D.adjoint_adjoint]
  have ha0 : u ≫ D.adjoint u = 0 := by
    have c := N.cstar (u ≫ D.adjoint u)
    rw [hself, haa, map_zero] at c
    exact (N.homNorm _ _).eq_zero_of_map_eq_zero' _ ((pow_eq_zero_iff two_ne_zero).mp c.symm)
  have c := N.cstar u
  rw [ha0, map_zero] at c
  exact (N.homNorm _ _).eq_zero_of_map_eq_zero' _ ((pow_eq_zero_iff two_ne_zero).mp c.symm)

end SymPlGH.CompactOpening
