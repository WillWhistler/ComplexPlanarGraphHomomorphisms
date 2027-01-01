module

public import SymPlGH.Literature.CompactOpeningPointCutGroupoid

/-!
# Unitary coherence of the finite cut presentation

The actual associator and the two point-unit maps are restricted to the
matched idempotents. They are unitary and satisfy the pentagon and the
local unit triangle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The monoidal structure on `Karoubi C`. -/
local instance pointCutCoherenceMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal

/-- Unitarity of a Karoubi isomorphism in the underlying dagger category. -/
def CornerUnitary (D : ComplexDagger C) {X Y : Karoubi C} (e : X ≅ Y) : Prop :=
  D.adjoint e.hom.f = e.inv.f

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The adjoint of a tensor product of morphisms is the tensor product of the adjoints. -/
theorem MonoidalDagger.adjoint_tensorHom (D : MonoidalDagger C) {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    D.adjoint (f ⊗ₘ g) = D.adjoint f ⊗ₘ D.adjoint g := by
  rw [tensorHom_def, D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight]
  exact (tensorHom_def' (D.adjoint f) (D.adjoint g)).symm

namespace CornerUnitary

variable (D : ComplexDagger C) {X Y Z : Karoubi C}

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The transport isomorphism along an equality of self-adjoint corners is unitary. -/
theorem eqToIso (e : X = Y) (selfAdjoint : D.adjoint X.p = X.p) :
    CornerUnitary D (CategoryTheory.eqToIso e) := by
  subst Y
  exact selfAdjoint

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The inverse of a unitary corner isomorphism is unitary. -/
theorem symm {i : X ≅ Y} (h : CornerUnitary D i) : CornerUnitary D i.symm := by
  change D.adjoint i.inv.f = i.hom.f
  rw [← h, D.adjoint_adjoint]

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The composite of unitary corner isomorphisms is unitary. -/
theorem trans {i : X ≅ Y} {j : Y ≅ Z} (hi : CornerUnitary D i) (hj : CornerUnitary D j) :
    CornerUnitary D (i ≪≫ j) := by
  change D.adjoint (i.hom.f ≫ j.hom.f) = j.inv.f ≫ i.inv.f
  rw [D.adjoint_comp, hi, hj]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The tensor product of unitary corner isomorphisms is unitary. -/
theorem tensorIso (M : MonoidalDagger C) {W : Karoubi C} {i : X ≅ Y} {j : Z ≅ W}
    (hi : CornerUnitary M.toComplexDagger i) (hj : CornerUnitary M.toComplexDagger j) :
    CornerUnitary M.toComplexDagger (i ⊗ᵢ j) := by
  change M.adjoint (i.hom.f ⊗ₘ j.hom.f) = i.inv.f ⊗ₘ j.inv.f
  rw [MonoidalDagger.adjoint_tensorHom, hi, hj]

end CornerUnitary

namespace PointCutLabels.Arrow

variable {A : Type*} [Group A] {P : Type*} {chart : UnitPointChart (C := C) P}
variable {L : PointCutLabels C A} {w x y z v : P}

/-- The local left unit is the projection at the left point of a cut. -/
def leftUnitIso (f : Arrow chart L x y) : chart.cutObject (𝟙_ C) x ⊗ f.cut ≅ f.cut :=
  IdempotentCompletion.cornerIso (λ_ (L.obj f.label)) (by
    change (chart.cut (𝟙_ C) x ⊗ₘ chart.cut (L.obj f.label) y) ≫ _ = _
    rw [chart.cut_tensor (𝟙_ C) (L.obj f.label) x y f.passes]
    exact rightUnitEnd_natural (λ_ (L.obj f.label)).hom (chart.point y))

/-- The local right unit is the projection at the right point of a cut. -/
def rightUnitIso (f : Arrow chart L x y) : f.cut ⊗ chart.cutObject (𝟙_ C) y ≅ f.cut :=
  IdempotentCompletion.cornerIso (ρ_ (L.obj f.label)) (by
    change (chart.cut (L.obj f.label) y ⊗ₘ chart.cut (𝟙_ C) y) ≫ _ = _
    rw [chart.cut_tensor (L.obj f.label) (𝟙_ C) y y (by simp)]
    exact rightUnitEnd_natural (ρ_ (L.obj f.label)).hom (chart.point y))

variable (D : MonoidalDagger C)
  (starRead : ∀ u x, chart.read (D.adjoint u) x = star (chart.read u x))

/-- The pentagon for four composable point cuts. -/
theorem pentagon (f : Arrow chart L v w) (g : Arrow chart L w x) (h : Arrow chart L x y)
    (k : Arrow chart L y z) :
    (α_ f.cut g.cut h.cut).hom ▷ k.cut ≫ (α_ f.cut (g.cut ⊗ h.cut) k.cut).hom ≫
      f.cut ◁ (α_ g.cut h.cut k.cut).hom =
      (α_ (f.cut ⊗ g.cut) h.cut k.cut).hom ≫ (α_ f.cut g.cut (h.cut ⊗ k.cut)).hom :=
  MonoidalCategory.pentagon f.cut g.cut h.cut k.cut

/-- The triangle uses the shared minimal unit projection. -/
theorem triangle (f : Arrow chart L x y) (g : Arrow chart L y z) :
    (α_ f.cut (chart.cutObject (𝟙_ C) y) g.cut).hom ≫ (𝟙 f.cut ⊗ₘ g.leftUnitIso.hom) =
      f.rightUnitIso.hom ⊗ₘ 𝟙 g.cut := by
  apply Karoubi.hom_ext
  let X := L.obj f.label
  let Y := L.obj g.label
  let p := chart.cut X y
  let q := chart.cut Y z
  let u := chart.cut (𝟙_ C) y
  let left := (p ⊗ₘ u) ⊗ₘ q
  let right := p ⊗ₘ (u ⊗ₘ q)
  change (left ≫ (α_ X (𝟙_ C) Y).hom) ≫ (p ⊗ₘ ((u ⊗ₘ q) ≫ (λ_ Y).hom)) =
    ((p ⊗ₘ u) ≫ (ρ_ X).hom) ⊗ₘ q
  have lp : p ⊗ₘ ((u ⊗ₘ q) ≫ (λ_ Y).hom) = right ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  have rp : ((p ⊗ₘ u) ≫ (ρ_ X).hom) ⊗ₘ q = left ≫ ((ρ_ X).hom ⊗ₘ 𝟙 Y) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  have idempotent : left ≫ left = left := by
    dsimp only [left]
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, chart.cut_idempotent,
      chart.cut_idempotent, chart.cut_idempotent]
  have support : left ≫ (α_ X (𝟙_ C) Y).hom ≫ right = left ≫ (α_ X (𝟙_ C) Y).hom := by
    rw [← associator_naturality p u q, ← Category.assoc, idempotent]
  have triangleEquation : (α_ X (𝟙_ C) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) =
      (ρ_ X).hom ⊗ₘ 𝟙 Y := by
    simpa only [id_tensorHom, tensorHom_id] using MonoidalCategory.triangle X Y
  rw [lp, rp, ← Category.assoc (left ≫ (α_ X (𝟙_ C) Y).hom), Category.assoc left (α_ X (𝟙_ C) Y).hom,
    support, Category.assoc, triangleEquation]

end PointCutLabels.Arrow
end SymPlGH.CompactOpening
