module

public import SymPlGH.Evaluation.Symmetric.PaletteInclusion
public import SymPlGH.Evaluation.Symmetric.GradeMonodromy

/-!
# Source inputs of the palette with the extras

Lemma 13.33 (square bounds) and Lemma 17.16. Square
bounds pass from a dagger category to its projection completion: the corner of a sum of squares
is a sum of squares (`DaggerKaroubi.square_bound`). Every arrow of the component with the extras
has an algebraic square bound, inherited from the extended opening (`component₂_squareBound`),
so every arrow of the palette with the extras has one (`palette₂_squareBound`). The unit of the
palette with the extras is live (`palette₂_unit_live`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.ComplexDagger.DaggerKaroubi

open CategoryTheory Idempotents

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] (d : ComplexDagger C)

attribute [local instance] SymPlGH.karoubiLinear

/-- The corner of an endomorphism of the carrier of a projection. -/
def corner (P : DaggerKaroubi d) (a : P.obj.X ⟶ P.obj.X) : P ⟶ P :=
  ObjectProperty.homMk ⟨P.obj.p ≫ a ≫ P.obj.p, by
    simp only [Category.assoc, ← Category.assoc P.obj.p P.obj.p, P.obj.idem]⟩

/-- The corner of a sum is the sum of the corners. -/
theorem corner_add (P : DaggerKaroubi d) (a b : P.obj.X ⟶ P.obj.X) :
    corner d P (a + b) = corner d P a + corner d P b :=
  underlying_injective d (by
    simp only [underlying, corner, Preadditive.add_comp, Preadditive.comp_add]
    rfl)

/-- The corner of zero is zero. -/
theorem corner_zero (P : DaggerKaroubi d) : corner d P 0 = 0 :=
  underlying_injective d (by
    simp only [underlying, corner, Limits.zero_comp, Limits.comp_zero]
    rfl)

/-- **The corner of a square is a square.** -/
theorem corner_squares (P : DaggerKaroubi d) {a : P.obj.X ⟶ P.obj.X} (h : a ∈ d.squares P.obj.X) :
    corner d P a ∈ (dagger d).squares P := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨⟨Y, g⟩, rfl⟩ := hx
    let Y' : DaggerKaroubi d := ⟨(toKaroubi C).obj Y, d.adjoint_id Y⟩
    let g' : P ⟶ Y' := ObjectProperty.homMk ⟨P.obj.p ≫ g, by
      change P.obj.p ≫ (P.obj.p ≫ g) ≫ 𝟙 Y = P.obj.p ≫ g
      rw [Category.comp_id, ← Category.assoc, P.obj.idem]⟩
    have e : corner d P (g ≫ d.adjoint g) = g' ≫ (dagger d).adjoint g' := by
      apply underlying_injective d
      have hp : d.adjoint P.obj.p = P.obj.p := P.property
      change P.obj.p ≫ (g ≫ d.adjoint g) ≫ P.obj.p = (P.obj.p ≫ g) ≫ d.adjoint (P.obj.p ≫ g)
      rw [d.adjoint_comp, hp]
      simp only [Category.assoc]
    rw [e]
    exact (dagger d).square_mem g'
  | zero =>
    rw [corner_zero]
    exact AddSubmonoid.zero_mem _
  | add x y _ _ hx hy =>
    rw [corner_add]
    exact AddSubmonoid.add_mem _ hx hy

/-- **Square bounds pass to the projection completion.** -/
theorem square_bound {P Q : DaggerKaroubi d} (f : P ⟶ Q) {r : ℝ}
    (h : d.SquareBound (underlying d f) r) : (dagger d).SquareBound f r := by
  refine ⟨h.1, ?_⟩
  have e : corner d P ((r : ℂ) • 𝟙 P.obj.X - underlying d f ≫ d.adjoint (underlying d f)) =
      (r : ℂ) • 𝟙 P - f ≫ (dagger d).adjoint f := by
    apply underlying_injective d
    have hf : P.obj.p ≫ underlying d f = underlying d f := Karoubi.p_comp f.hom
    have hf' : d.adjoint (underlying d f) ≫ P.obj.p = d.adjoint (underlying d f) := by
      have := congrArg d.adjoint hf
      rwa [d.adjoint_comp, (show d.adjoint P.obj.p = P.obj.p from P.property)] at this
    have hR : underlying d ((r : ℂ) • 𝟙 P - f ≫ (dagger d).adjoint f) =
        (r : ℂ) • P.obj.p - underlying d f ≫ d.adjoint (underlying d f) := by
      let U : (P ⟶ P) →ₗ[ℂ] (P.obj.X ⟶ P.obj.X) :=
        { toFun := underlying d, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      change U ((r : ℂ) • 𝟙 P - f ≫ (dagger d).adjoint f) = _
      rw [map_sub, map_smul]
      rfl
    have hL : underlying d (corner d P ((r : ℂ) • 𝟙 P.obj.X - underlying d f ≫ d.adjoint (underlying d f))) =
        P.obj.p ≫ ((r : ℂ) • 𝟙 P.obj.X - underlying d f ≫ d.adjoint (underlying d f)) ≫ P.obj.p := rfl
    rw [hR, hL]
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      P.obj.idem, Category.assoc, hf', ← Category.assoc, hf]
  rw [← e]
  exact corner_squares d P h.2

end SymPlGH.ComplexDagger.DaggerKaroubi

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] Extension.openedMonoidal₂ monoidal_opened_preadditive monoidal_opened_linear
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal

attribute [local instance] IdempotentCompletion.monoidal karoubiLinear CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear palette₂ProjectionMonoidal

variable (χ : K.ComponentDatum)

/-- Squares of the extended opening map to squares of the component with the extras. -/
theorem toComponent₂_squares {X : χ.ext.Opened₂} {a : X ⟶ X}
    (h : a ∈ χ.ext.openedDagger₂.toComplexDagger.squares X) :
    (toComponent₂ χ).map a ∈ (component₂Dagger χ).toComplexDagger.squares ((toComponent₂ χ).obj X) := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨⟨Z, g⟩, rfl⟩ := hx
    rw [CategoryTheory.Functor.map_comp, toComponent₂_map_adjoint]
    exact (component₂Dagger χ).toComplexDagger.square_mem _
  | zero =>
    rw [Functor.map_zero]
    exact AddSubmonoid.zero_mem _
  | add x y _ _ hx hy =>
    rw [Functor.map_add]
    exact AddSubmonoid.add_mem _ hx hy

/-- **Every arrow of the component with the extras has an algebraic square bound.** -/
theorem component₂_squareBound {X Y : χ.ext.Opened₂} (f : (toComponent₂ χ).obj X ⟶ (toComponent₂ χ).obj Y) :
    ∃ r : ℝ, (component₂Dagger χ).toComplexDagger.SquareBound f r := by
  obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (nullRel {χ.char})).map_surjective f
  obtain ⟨r, hr, hsq⟩ := χ.ext.opened_square_bound₂ g
  refine ⟨r, hr, ?_⟩
  have := toComponent₂_squares χ hsq
  rw [Functor.map_sub, Functor.map_smul, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_comp, toComponent₂_map_adjoint] at this
  exact this

/-- **Every arrow of the palette with the extras has an algebraic square bound** (the source
bounds of Lemma 13.33). -/
theorem palette₂_squareBound {X Y : UnitPalette₂ χ} (f : X ⟶ Y) :
    ∃ r : ℝ, (paletteDagger₂ χ).toComplexDagger.SquareBound f r := by
  obtain ⟨r, h⟩ := component₂_squareBound χ (X := X.obj.X.as) (Y := Y.obj.X.as)
    (DaggerKaroubi.underlying _ f)
  exact ⟨r, DaggerKaroubi.square_bound _ f h⟩

/-- **The unit of the palette with the extras is live.** -/
theorem palette₂_unit_live : 𝟙 (𝟙_ (UnitPalette₂ χ)) ≠ 0 := by
  intro h
  have h' : (toComponent₂ χ).map (𝟙 (𝟙_ χ.ext.Opened₂)) = 0 := by
    rw [CategoryTheory.Functor.map_id]
    exact congrArg (fun k => DaggerKaroubi.underlying _ k) h
  exact id_unit_not_null χ.ext.openedDagger₂ χ.char ((toComponent₂_map_eq_zero_iff χ _).mp h')

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
