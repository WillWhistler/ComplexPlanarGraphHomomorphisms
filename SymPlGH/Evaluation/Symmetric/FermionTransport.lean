module

public import SymPlGH.Literature.CompactOpeningInvertibleUnitAction
public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Moving a square of the fermion between categories

See Lemma 17.16. For an isomorphism
`ε : f ⊗ f ≅ 𝟙` the contraction identity `(ε ⊗ I_f) λ = α (I_f ⊗ ε) ρ` holds whenever the self-braiding of `f` is
`-1` (`squareContracts_of_braiding`: naturality of `β_(f,-)` at `ε` with the hexagon, the two signs cancelling). It
passes along monoidal functors (`squareContracts_map`), and survives multiplying `ε` by an automorphism `g` of the
unit when the two actions of `g` on `f` agree (`squareContracts_comp_unit`). These actions are carried by monoidal
functors (`map_leftUnitEnd`, `map_rightUnitEnd`), so their agreement passes along functors full on the endomorphisms
of the unit (`unitEnd_eq_map`) and along isomorphisms (`unitEnd_eq_of_iso`). With a dagger, an isomorphism `ε` whose
`ε^{-1} (ε^{-1})^†` is a square `g g^†` of an endomorphism of the unit becomes unitary after multiplying by `g`
(`unitarySquare`), the endomorphisms of the unit commuting. Finally a point-free object `F` (no nonzero arrow
`𝟙 → F`) shifts no corner of an invertible object: `X → X ⊗ F` is zero (`eq_zero_of_pointFree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe u v u' v'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Contraction

variable {f : C}

/-- **The contraction identity from the self-braiding `-1`**: naturality of the braiding of `f` at `ε : f ⊗ f → 𝟙`,
the hexagon and `β_(f,f) = -1` (twice) give `α (I_f ⊗ ε) ρ = (ε ⊗ I_f) λ`. -/
theorem squareContracts_of_braiding [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [BraidedCategory C] (hβ : (β_ f f).hom = -𝟙 (f ⊗ f)) (ε : f ⊗ f ≅ 𝟙_ C) :
    (α_ f f f).hom ≫ (f ◁ ε.hom) ≫ (ρ_ f).hom = (ε.hom ▷ f) ≫ (λ_ f).hom := by
  have hβ' : (β_ f f).hom = (-1 : ℂ) • 𝟙 (f ⊗ f) := by
    rw [hβ, neg_one_smul]
  have nat := BraidedCategory.braiding_naturality_right f ε.hom
  rw [braiding_tensorUnit_right, BraidedCategory.braiding_tensor_right_hom, hβ'] at nat
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, smul_smul, neg_mul, one_mul, neg_neg,
    one_smul, Category.id_comp, Iso.inv_hom_id_assoc] at nat
  calc (α_ f f f).hom ≫ (f ◁ ε.hom) ≫ (ρ_ f).hom
      = (α_ f f f).hom ≫ ((f ◁ ε.hom) ≫ (ρ_ f).hom ≫ (λ_ f).inv) ≫ (λ_ f).hom := by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = (ε.hom ▷ f) ≫ (λ_ f).hom := by
        rw [nat]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

/-- **The contraction identity passes along monoidal functors**, for the square
`F f ⊗ F f ≅ F (f ⊗ f) ≅ F 𝟙 ≅ 𝟙`. -/
theorem squareContracts_map (G : C ⥤ D) [G.Monoidal] (ε : f ⊗ f ≅ 𝟙_ C)
    (h : (α_ f f f).hom ≫ (f ◁ ε.hom) ≫ (ρ_ f).hom = (ε.hom ▷ f) ≫ (λ_ f).hom) :
    (α_ (G.obj f) (G.obj f) (G.obj f)).hom ≫
        (G.obj f ◁ (Functor.Monoidal.μIso G f f ≪≫ G.mapIso ε ≪≫ (Functor.Monoidal.εIso G).symm).hom) ≫
        (ρ_ (G.obj f)).hom =
      ((Functor.Monoidal.μIso G f f ≪≫ G.mapIso ε ≪≫ (Functor.Monoidal.εIso G).symm).hom ▷ G.obj f) ≫
        (λ_ (G.obj f)).hom := by
  have hG := congrArg G.map h
  simp only [Functor.map_comp] at hG
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom,
    Functor.Monoidal.εIso_inv, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Functor.LaxMonoidal.right_unitality, Functor.LaxMonoidal.left_unitality]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (G.obj f) (Functor.OplaxMonoidal.η G) (Functor.LaxMonoidal.ε G),
    Functor.Monoidal.η_ε, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    ← comp_whiskerRight_assoc (Functor.OplaxMonoidal.η G) (Functor.LaxMonoidal.ε G), Functor.Monoidal.η_ε,
    id_whiskerRight, Category.id_comp, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← Functor.LaxMonoidal.associativity_assoc, hG, Functor.LaxMonoidal.μ_natural_left_assoc]

end Contraction

section UnitActions

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Preadditive D] [Linear ℂ D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D]

/-- **The contraction identity survives multiplying the square by an automorphism of the unit whose two actions
on `f` agree.** -/
theorem squareContracts_comp_unit {f : C} (ε : f ⊗ f ≅ 𝟙_ C) (g : 𝟙_ C ≅ 𝟙_ C)
    (h : (α_ f f f).hom ≫ (f ◁ ε.hom) ≫ (ρ_ f).hom = (ε.hom ▷ f) ≫ (λ_ f).hom)
    (hg : leftUnitEnd f g.hom = rightUnitEnd f g.hom) :
    (α_ f f f).hom ≫ (f ◁ (ε ≪≫ g).hom) ≫ (ρ_ f).hom = ((ε ≪≫ g).hom ▷ f) ≫ (λ_ f).hom := by
  have left : (α_ f f f).hom ≫ (f ◁ (ε ≪≫ g).hom) ≫ (ρ_ f).hom =
      ((α_ f f f).hom ≫ (f ◁ ε.hom) ≫ (ρ_ f).hom) ≫ rightUnitEnd f g.hom := by
    simp only [rightUnitEnd, Iso.trans_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Iso.hom_inv_id_assoc]
  have right : ((ε ≪≫ g).hom ▷ f) ≫ (λ_ f).hom = ((ε.hom ▷ f) ≫ (λ_ f).hom) ≫ leftUnitEnd f g.hom := by
    simp only [leftUnitEnd, Iso.trans_hom, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
  rw [left, right, h, hg]

/-- **A monoidal functor carries the left action of the unit endomorphisms.** -/
theorem map_leftUnitEnd (G : C ⥤ D) [G.Monoidal] [G.Additive] (X : C) (e : 𝟙_ C ⟶ 𝟙_ C) :
    G.map (leftUnitEnd X e) =
      leftUnitEnd (G.obj X) ((Functor.Monoidal.εIso G).hom ≫ G.map e ≫ (Functor.Monoidal.εIso G).inv) := by
  have lu := Functor.LaxMonoidal.left_unitality G X
  have lu' : G.map (λ_ X).hom = Functor.OplaxMonoidal.δ G (𝟙_ C) X ≫ (Functor.OplaxMonoidal.η G ▷ G.obj X) ≫
      (λ_ (G.obj X)).hom := by
    rw [lu]
    simp only [← comp_whiskerRight_assoc, Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp,
      Functor.Monoidal.δ_μ_assoc]
  have lu'' : G.map (λ_ X).inv = (λ_ (G.obj X)).inv ≫ (Functor.LaxMonoidal.ε G ▷ G.obj X) ≫
      Functor.LaxMonoidal.μ G (𝟙_ C) X := by
    rw [← Functor.mapIso_inv, ← Iso.inv_ext' (show (G.mapIso (λ_ X)).hom ≫ _ = 𝟙 _ from ?_)]
    rw [Functor.mapIso_hom, lu']
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Functor.Monoidal.η_ε,
      id_whiskerRight, Category.id_comp, Functor.Monoidal.δ_μ]
  simp only [leftUnitEnd, Functor.map_comp, lu', lu'', Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv,
    comp_whiskerRight, Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.μ_δ_assoc]

/-- **A monoidal functor carries the right action of the unit endomorphisms.** -/
theorem map_rightUnitEnd (G : C ⥤ D) [G.Monoidal] [G.Additive] (X : C) (e : 𝟙_ C ⟶ 𝟙_ C) :
    G.map (rightUnitEnd X e) =
      rightUnitEnd (G.obj X) ((Functor.Monoidal.εIso G).hom ≫ G.map e ≫ (Functor.Monoidal.εIso G).inv) := by
  have ru := Functor.LaxMonoidal.right_unitality G X
  have ru' : G.map (ρ_ X).hom = Functor.OplaxMonoidal.δ G X (𝟙_ C) ≫ (G.obj X ◁ Functor.OplaxMonoidal.η G) ≫
      (ρ_ (G.obj X)).hom := by
    rw [ru]
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.η_ε, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Functor.Monoidal.δ_μ_assoc]
  have ru'' : G.map (ρ_ X).inv = (ρ_ (G.obj X)).inv ≫ (G.obj X ◁ Functor.LaxMonoidal.ε G) ≫
      Functor.LaxMonoidal.μ G X (𝟙_ C) := by
    rw [← Functor.mapIso_inv, ← Iso.inv_ext' (show (G.mapIso (ρ_ X)).hom ≫ _ = 𝟙 _ from ?_)]
    rw [Functor.mapIso_hom, ru']
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Functor.Monoidal.η_ε, MonoidalCategory.whiskerLeft_id, Category.id_comp, Functor.Monoidal.δ_μ]
  simp only [rightUnitEnd, Functor.map_comp, ru', ru'', Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_right_assoc, Functor.Monoidal.μ_δ_assoc]

/-- **A monoidal functor carries a self-passage `-1`**: if `(f ⊗ f) h = -(f ⊗ f)`, then
`(G f ⊗ G f) (μ G(h) δ) = -(G f ⊗ G f)`. -/
theorem map_tensor_sign (G : C ⥤ D) [G.Monoidal] [G.Additive] {X : C} (f : X ⟶ X) (h : X ⊗ X ⟶ X ⊗ X)
    (sign : (f ⊗ₘ f) ≫ h = -(f ⊗ₘ f)) :
    (G.map f ⊗ₘ G.map f) ≫ (Functor.LaxMonoidal.μ G X X ≫ G.map h ≫ Functor.OplaxMonoidal.δ G X X) =
      -(G.map f ⊗ₘ G.map f) := by
  have m := congrArg G.map sign
  rw [Functor.map_comp, Functor.map_neg, Functor.Monoidal.map_tensor] at m
  have m' := congrArg (fun k => Functor.LaxMonoidal.μ G X X ≫ k ≫ Functor.OplaxMonoidal.δ G X X) m
  simp only [Category.assoc, Preadditive.neg_comp, Preadditive.comp_neg, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.μ_δ, Category.comp_id] at m'
  simpa only [Category.assoc] using m'

/-- **Agreement of the two unit actions passes along a monoidal functor full on the endomorphisms of the unit.** -/
theorem unitEnd_eq_map (G : C ⥤ D) [G.Monoidal] [G.Additive] {X : C}
    (full : ∀ e : G.obj (𝟙_ C) ⟶ G.obj (𝟙_ C), ∃ e₀ : 𝟙_ C ⟶ 𝟙_ C, G.map e₀ = e)
    (h : ∀ e : 𝟙_ C ⟶ 𝟙_ C, leftUnitEnd X e = rightUnitEnd X e) (e : 𝟙_ D ⟶ 𝟙_ D) :
    leftUnitEnd (G.obj X) e = rightUnitEnd (G.obj X) e := by
  obtain ⟨e₀, he₀⟩ := full ((Functor.Monoidal.εIso G).inv ≫ e ≫ (Functor.Monoidal.εIso G).hom)
  have ee : e = (Functor.Monoidal.εIso G).hom ≫ G.map e₀ ≫ (Functor.Monoidal.εIso G).inv := by
    rw [he₀]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rw [ee, ← map_leftUnitEnd, ← map_rightUnitEnd, h e₀]

/-- **Agreement of the two unit actions passes along isomorphisms.** -/
theorem unitEnd_eq_of_iso {X Y : C} (i : X ≅ Y) (e : 𝟙_ C ⟶ 𝟙_ C) (h : leftUnitEnd X e = rightUnitEnd X e) :
    leftUnitEnd Y e = rightUnitEnd Y e := by
  have l := leftUnitEnd_natural i.hom e
  have r := rightUnitEnd_natural i.hom e
  apply (cancel_epi i.hom).mp
  rw [← l, ← r, h]

/-- **Agreement of the two unit actions passes to retracts.** -/
theorem unitEnd_eq_of_retract {X Y : C} (i : X ⟶ Y) (r : Y ⟶ X) (hir : i ≫ r = 𝟙 X) (e : 𝟙_ C ⟶ 𝟙_ C)
    (h : leftUnitEnd Y e = rightUnitEnd Y e) : leftUnitEnd X e = rightUnitEnd X e := by
  have l := leftUnitEnd_natural i e
  have r' := rightUnitEnd_natural i e
  calc leftUnitEnd X e = leftUnitEnd X e ≫ i ≫ r := by rw [hir, Category.comp_id]
    _ = i ≫ leftUnitEnd Y e ≫ r := by rw [← Category.assoc, l, Category.assoc]
    _ = i ≫ rightUnitEnd Y e ≫ r := by rw [h]
    _ = rightUnitEnd X e ≫ i ≫ r := by rw [← Category.assoc, ← r', Category.assoc]
    _ = rightUnitEnd X e := by rw [hir, Category.comp_id]

/-- The endomorphisms of the unit commute. -/
theorem unitEnd_comp_comm (a b : 𝟙_ C ⟶ 𝟙_ C) : a ≫ b = b ≫ a := by
  have h := rightUnitEnd_natural a b
  simp only [rightUnitEnd_unit] at h
  exact h.symm

variable (d : MonoidalDagger C)

/-- **The unitary square**: an isomorphism `ε : f ⊗ f ≅ 𝟙` multiplied by an endomorphism `g` of the unit with
`ε^{-1} (ε^{-1})^† = g g^†`. -/
def unitarySquare {f : C} (ε : f ⊗ f ≅ 𝟙_ C) (g : 𝟙_ C ⟶ 𝟙_ C)
    (hg : ε.inv ≫ d.adjoint ε.inv = g ≫ d.adjoint g) : f ⊗ f ≅ 𝟙_ C where
  hom := ε.hom ≫ g
  inv := d.adjoint (ε.hom ≫ g)
  hom_inv_id := by
    rw [d.adjoint_comp, Category.assoc, ← Category.assoc g, ← hg, Category.assoc, Iso.hom_inv_id_assoc,
      ← d.adjoint_comp, Iso.hom_inv_id, d.adjoint_id]
  inv_hom_id := by
    rw [d.adjoint_comp, Category.assoc, unitEnd_comp_comm (d.adjoint g) (d.adjoint ε.hom ≫ ε.hom ≫ g),
      Category.assoc, Category.assoc, ← hg, Iso.hom_inv_id_assoc, ← d.adjoint_comp, Iso.inv_hom_id,
      d.adjoint_id]

/-- The underlying arrow of the unitary square is `ε.hom ≫ g`. -/
theorem unitarySquare_hom {f : C} (ε : f ⊗ f ≅ 𝟙_ C) (g : 𝟙_ C ⟶ 𝟙_ C)
    (hg : ε.inv ≫ d.adjoint ε.inv = g ≫ d.adjoint g) : (unitarySquare d ε g hg).hom = ε.hom ≫ g :=
  rfl

/-- The unitary square of the fermion is unitary. -/
theorem unitarySquare_unitary {f : C} (ε : f ⊗ f ≅ 𝟙_ C) (g : 𝟙_ C ⟶ 𝟙_ C)
    (hg : ε.inv ≫ d.adjoint ε.inv = g ≫ d.adjoint g) :
    d.adjoint (unitarySquare d ε g hg).hom = (unitarySquare d ε g hg).inv :=
  rfl

/-- The automorphism of the unit by which the unitary square differs from `ε`. -/
def unitarySquareUnit {f : C} (ε : f ⊗ f ≅ 𝟙_ C) (g : 𝟙_ C ⟶ 𝟙_ C)
    (hg : ε.inv ≫ d.adjoint ε.inv = g ≫ d.adjoint g) : 𝟙_ C ≅ 𝟙_ C :=
  ε.symm ≪≫ unitarySquare d ε g hg

/-- The underlying arrow of the unit of the unitary square is `g`. -/
theorem unitarySquareUnit_hom {f : C} (ε : f ⊗ f ≅ 𝟙_ C) (g : 𝟙_ C ⟶ 𝟙_ C)
    (hg : ε.inv ≫ d.adjoint ε.inv = g ≫ d.adjoint g) : (unitarySquareUnit d ε g hg).hom = g := by
  simp only [unitarySquareUnit, Iso.trans_hom, Iso.symm_hom, unitarySquare_hom, Iso.inv_hom_id_assoc]

/-- The unitary square of the fermion is `ε` followed by the unit isomorphism. -/
theorem unitarySquare_eq {f : C} (ε : f ⊗ f ≅ 𝟙_ C) (g : 𝟙_ C ⟶ 𝟙_ C)
    (hg : ε.inv ≫ d.adjoint ε.inv = g ≫ d.adjoint g) :
    unitarySquare d ε g hg = ε ≪≫ unitarySquareUnit d ε g hg := by
  ext
  simp only [Iso.trans_hom, unitarySquareUnit_hom, unitarySquare_hom]

end UnitActions

section PointFree

variable [Preadditive C] [MonoidalPreadditive C]

/-- **A point-free object shifts no corner of an invertible object**: if every arrow `𝟙 → F` is zero, so is every
arrow `X → X ⊗ F` out of an invertible `X`. -/
theorem eq_zero_of_pointFree {X F : C} (h : TensorInverse X) (hF : ∀ g : 𝟙_ C ⟶ F, g = 0) (φ : X ⟶ X ⊗ F) :
    φ = 0 := by
  have g0 := hF (h.inverseTensorIso.inv ≫ (h.inverse ◁ φ) ≫ (α_ h.inverse X F).inv ≫
    (h.inverseTensorIso.hom ▷ F) ≫ (λ_ F).hom)
  have w : h.inverse ◁ φ = 0 := by
    have e := congrArg (fun k => h.inverseTensorIso.hom ≫ k ≫ (λ_ F).inv ≫ (h.inverseTensorIso.inv ▷ F) ≫
      (α_ h.inverse X F).hom) g0
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id,
      ← comp_whiskerRight_assoc,
      id_whiskerRight, Category.id_comp, Limits.zero_comp, Limits.comp_zero] using e
  apply h.tensorLeftEquivalence.inverse.map_injective
  change h.inverse ◁ φ = h.inverse ◁ 0
  rw [w, MonoidalPreadditive.whiskerLeft_zero]

end PointFree

end SymPlGH.CompactOpening
