module

public import SymPlGH.Evaluation.Symmetric.CodeExtension
public import SymPlGH.Evaluation.Symmetric.KernelQuotient
public import SymPlGH.Evaluation.Frames.Point
public import SymPlGH.Evaluation.Symmetric.GradeMonodromy

/-!
# A unit component of the first opening and its opened grades

See Theorem 17.5 and Lemmas 17.15 and 17.16.

The unit of the first opening splits into the points of its unit spectrum Theorem 13.16. The code
is opened in the palette with the extras Lemma 16.4; a component datum fixes an extension and a
unit character of the extended opening (`ComponentDatum`). The unit component is the quotient of the
first opening by the arrows whose images vanish in the null quotient of the extended opening at that
character (Section 17): the first opening restricted to the words of `F₁` inside the component with
the extras. `OpenedGrades` records, on such a component, the opened grade projectors of the
strand Lemma 17.15: an abelian law on the opened labels, natural grade projectors whose
value at the strand is `P̂_a`, the coisometries `√s μ_ab` onto `V_(a+b)`, the closure `d` of each
`V_a`, and the scalar double crossing of two strands.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open SymPlGH.Evaluation.Frames

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

attribute [local instance] openedMonoidal openedBraided monoidal_opened_preadditive
  monoidal_opened_linear Extension.openedMonoidal₂ Extension.mapOMonoidal

section Component

variable {K} (χ : K.ComponentDatum)

/-- The arrows null at the character form a congruence on the extended opening. -/
theorem extended_congruence :
    Congruence (nullRel ({χ.char} : Set (UnitCharacter χ.ext.openedDagger₂))) :=
  nullRel_congruence _ (fun f => χ.ext.opened_square_bound₂ f)

attribute [local instance] extended_congruence nullRel_whiskerStable

/-- The component of the extended opening at the character. -/
def Component₂ : Type :=
  CategoryTheory.Quotient (nullRel ({χ.char} : Set (UnitCharacter χ.ext.openedDagger₂)))

/-- The category of the component with the extras. -/
instance component₂Category : Category (Component₂ χ) :=
  inferInstanceAs (Category (CategoryTheory.Quotient
    (nullRel ({χ.char} : Set (UnitCharacter χ.ext.openedDagger₂)))))

/-- The additive structure of the component with the extras. -/
@[instance_reducible]
def component₂Preadditive : Preadditive (Component₂ χ) := nullPreadditive _

attribute [local instance] component₂Preadditive

/-- The linear structure of the component with the extras. -/
@[instance_reducible]
def component₂Linear : Linear ℂ (Component₂ χ) := nullLinear _

attribute [local instance] component₂Linear

/-- The monoidal structure of the component with the extras. -/
@[instance_reducible]
def component₂Monoidal : MonoidalCategory (Component₂ χ) := nullMonoidal _

attribute [local instance] component₂Monoidal

/-- The second component is monoidal preadditive. -/
theorem component₂MonoidalPreadditive : MonoidalPreadditive (Component₂ χ) :=
  null_monoidal_preadditive _

attribute [local instance] component₂MonoidalPreadditive

/-- The second component is monoidal linear. -/
theorem component₂MonoidalLinear : MonoidalLinear ℂ (Component₂ χ) := null_monoidal_linear _

attribute [local instance] component₂MonoidalLinear

/-- The dagger of the component with the extras. -/
def component₂Dagger : MonoidalDagger (Component₂ χ) := nullMonoidalDagger _

/-- The projection onto the component with the extras. -/
def toComponent₂ : χ.ext.Opened₂ ⥤ Component₂ χ := CategoryTheory.Quotient.functor _

/-- The functor to the second component is additive. -/
theorem to_component₂additive : (toComponent₂ χ).Additive := nullFunctorAdditive _

/-- The functor to the second component is linear. -/
theorem to_component₂linear : (toComponent₂ χ).Linear ℂ := nullFunctorLinear _

/-- The projection onto the component with the extras is monoidal. -/
@[instance_reducible]
def toComponent₂Monoidal : (toComponent₂ χ).Monoidal := nullProjectionMonoidal _

attribute [local instance] to_component₂additive to_component₂linear toComponent₂Monoidal

/-- The functor to the second component preserves adjoints. -/
theorem toComponent₂_map_adjoint {X Y : χ.ext.Opened₂} (f : X ⟶ Y) :
    (toComponent₂ χ).map (χ.ext.openedDagger₂.adjoint f) =
      (component₂Dagger χ).adjoint ((toComponent₂ χ).map f) := rfl

/-- A map vanishes in the second component iff it is null. -/
theorem toComponent₂_map_eq_zero_iff {X Y : χ.ext.Opened₂} (f : X ⟶ Y) :
    (toComponent₂ χ).map f = 0 ↔ IsNull ({χ.char} : Set (UnitCharacter χ.ext.openedDagger₂)) f :=
  nullQuotient_map_eq_zero_iff _ f

/-- The first opening read in the component with the extras. -/
def toExtended : K.Opened₁ ⥤ Component₂ χ := χ.ext.mapO ⋙ toComponent₂ χ

/-- The functor to the extended component on maps. -/
theorem toExtended_map {X Y : K.Opened₁} (f : X ⟶ Y) :
    (toExtended χ).map f = (toComponent₂ χ).map (χ.ext.mapO.map f) := rfl

/-- The functor to the extended component is additive. -/
theorem to_extended_additive : (toExtended χ).Additive :=
  inferInstanceAs (χ.ext.mapO ⋙ toComponent₂ χ).Additive

/-- The functor to the extended component is linear. -/
theorem to_extended_linear : (toExtended χ).Linear ℂ :=
  inferInstanceAs ((χ.ext.mapO ⋙ toComponent₂ χ).Linear ℂ)

/-- The reading in the component with the extras is monoidal. -/
@[instance_reducible]
def toExtendedMonoidal : (toExtended χ).Monoidal :=
  inferInstanceAs (χ.ext.mapO ⋙ toComponent₂ χ).Monoidal

attribute [local instance] to_extended_additive to_extended_linear toExtendedMonoidal

/-- The reading in the component with the extras preserves the daggers. -/
theorem toExtended_adjoint {X Y : K.Opened₁} (f : X ⟶ Y) :
    (toExtended χ).map (K.openedDagger.adjoint f) =
      (component₂Dagger χ).adjoint ((toExtended χ).map f) := by
  rw [toExtended_map, toExtended_map, χ.ext.map_adjoint f]
  exact toComponent₂_map_adjoint χ _

variable (K) in
/-- **A unit component of the first opening**: the quotient of the first opening by the arrows
whose images vanish in the component with the extras (Theorem 17.5). -/
def Component (χ : K.ComponentDatum) : Type := CategoryTheory.Quotient (toExtended χ).homRel

/-- The category of a unit component. -/
instance componentCategory : Category (K.Component χ) :=
  inferInstanceAs (Category (CategoryTheory.Quotient (toExtended χ).homRel))

/-- The identified arrows form a congruence. -/
theorem component_congruence : Congruence (toExtended χ).homRel := inferInstance

/-- The identified arrows are stable under whiskering. -/
theorem component_whisker_stable : CategoryTheory.Quotient.WhiskerStable (toExtended χ).homRel :=
  kernel_whiskerStable (toExtended χ)

/-- The additive structure of a unit component. -/
@[instance_reducible]
def componentPreadditive : Preadditive (K.Component χ) := kernelPreadditive (toExtended χ)

attribute [local instance] componentPreadditive

/-- The linear structure of a unit component. -/
@[instance_reducible]
def componentLinear : Linear ℂ (K.Component χ) := kernelLinear (toExtended χ)

attribute [local instance] componentLinear

/-- The monoidal structure of a unit component. -/
@[instance_reducible]
def componentMonoidal : MonoidalCategory (K.Component χ) := kernelMonoidal (toExtended χ)

attribute [local instance] componentMonoidal

/-- The braiding of a unit component. -/
@[instance_reducible]
def componentBraided : @BraidedCategory (K.Component χ) _ (componentMonoidal χ) :=
  kernelBraided (toExtended χ)

/-- The unit component is monoidal preadditive. -/
theorem component_monoidal_preadditive : MonoidalPreadditive (K.Component χ) :=
  kernel_monoidal_preadditive (toExtended χ)

attribute [local instance] component_monoidal_preadditive

/-- The unit component is monoidal linear. -/
theorem component_monoidal_linear : MonoidalLinear ℂ (K.Component χ) :=
  kernel_monoidal_linear (toExtended χ)

/-- The projection onto a unit component. -/
abbrev toComponent : K.Opened₁ ⥤ K.Component χ := CategoryTheory.Quotient.functor _

/-- The projection onto a unit component is additive. -/
theorem to_component_additive : (toComponent χ).Additive := kernelFunctorAdditive (toExtended χ)

/-- The projection onto a unit component is linear. -/
theorem to_component_linear : (toComponent χ).Linear ℂ := kernelFunctorLinear (toExtended χ)

/-- The projection onto a unit component is monoidal. -/
@[instance_reducible]
def toComponentMonoidal : (toComponent χ).Monoidal := kernelProjectionMonoidal (toExtended χ)

/-- The projection onto a unit component is full. -/
theorem toComponent_map_surjective {X Y : K.Opened₁} (f : (toComponent χ).obj X ⟶ (toComponent χ).obj Y) :
    ∃ g : X ⟶ Y, (toComponent χ).map g = f :=
  (CategoryTheory.Quotient.functor (toExtended χ).homRel).map_surjective f

/-- An arrow vanishes in a unit component exactly when its reading with the extras vanishes. -/
theorem toComponent_map_eq_zero_iff {X Y : K.Opened₁} (f : X ⟶ Y) :
    (toComponent χ).map f = 0 ↔ (toExtended χ).map f = 0 :=
  kernel_map_eq_zero_iff (toExtended χ) f

/-- The dagger of a unit component. -/
def componentDagger' : MonoidalDagger (K.Component χ) :=
  kernelMonoidalDagger (toExtended χ) K.openedDagger (component₂Dagger χ) (toExtended_adjoint χ)

/-- The dagger of the unit component on images of maps. -/
theorem componentDagger'_map {X Y : K.Opened₁} (f : X ⟶ Y) :
    (componentDagger' χ).adjoint ((toComponent χ).map f) = (toComponent χ).map (K.openedDagger.adjoint f) :=
  rfl

/-- The unit of a unit component is live. -/
theorem component_unit_ne_zero : 𝟙 (𝟙_ (K.Component χ)) ≠ 0 := by
  intro h
  have h' : (toComponent χ).map (𝟙 (𝟙_ K.Opened₁)) = 0 := ((toComponent χ).map_id _).trans h
  rw [toComponent_map_eq_zero_iff, toExtended_map, CategoryTheory.Functor.map_id] at h'
  exact id_unit_not_null χ.ext.openedDagger₂ χ.char ((toComponent₂_map_eq_zero_iff χ _).mp h')

end Component


end SymPlGH.Evaluation.Symmetric.CodeOpeningData

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open SymPlGH.Evaluation.Frames

variable {F₁ : Alphabet Unit} (Φ : TypedFamily F₁)

/-- The coordinate COPY of the strand as a map of ranges. -/
def strandCopy (mem : copyMatrix (Fin (F₁.dim ())) ∈
    F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))) :
    Φ.strandRange ⟶ Φ.strandRange ⊗ Φ.strandRange :=
  ObjectProperty.homMk
    ⟨Obj.ofMem (X := ⟨.letter ()⟩) (Y := ⟨.tensor (.letter ()) (.letter ())⟩) _ mem, by
      change 𝟙 _ ≫ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
      rw [tensorHom_id, id_whiskerRight]
      exact (Category.id_comp _).trans (Category.comp_id _)⟩

/-- The unit vector `η = Σ e_i` of the strand as a map of ranges. -/
def strandUnit (mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈
    F₁.homSpan .empty (.letter ())) : 𝟙_ Φ.Ranges ⟶ Φ.strandRange :=
  ObjectProperty.homMk
    ⟨Obj.ofMem (X := ⟨.empty⟩) (Y := ⟨.letter ()⟩) _ mem, by
      change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
      exact (Category.id_comp _).trans (Category.comp_id _)⟩

/-- The native cup of the strand as a map of ranges. -/
def strandCup : 𝟙_ Φ.Ranges ⟶ Φ.strandRange ⊗ Φ.strandRange :=
  ObjectProperty.homMk
    ⟨Obj.ofMem (X := ⟨.empty⟩) (Y := ⟨.tensor (.letter ()) (.letter ())⟩) _ (Φ.duals.coev_mem ()), by
      change 𝟙 _ ≫ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
      rw [tensorHom_id, id_whiskerRight]
      exact (Category.id_comp _).trans (Category.comp_id _)⟩

namespace CodeOpeningData

variable {Φ} {Kin : Structural.CodeOpeningInput Φ.passage} (K : CodeOpeningData Φ Kin)

attribute [local instance] openedMonoidal openedBraided monoidal_opened_preadditive
  monoidal_opened_linear

section Grades

variable (χ : K.ComponentDatum)

attribute [local instance] componentPreadditive componentLinear componentMonoidal componentBraided
  component_monoidal_preadditive component_monoidal_linear

/-- A map of ranges in a unit component of the first opening. -/
abbrev inComponent {X Y : Φ.Ranges} (f : X ⟶ Y) :
    (toComponent χ).obj X ⟶ (toComponent χ).obj Y :=
  (toComponent χ).map ((inclusion (centralImage K.J) K.fib).map f)

/-- The dagger of a unit component. -/
abbrev componentDagger : MonoidalDagger (K.Component χ) := componentDagger' χ

/-- **The opened grades of the strand on a unit component** (Lemma 17.15 and Theorem 13.16,
and the double crossing of Lemma 17.16): an abelian law on the opened labels, natural
grade projectors whose value at the strand is `P̂_a = √d ρ (p_a ⊗ 1)`, `P̂_0 η = η`, the
coisometries `√s μ_ab` onto `V_(a+b)` for `μ = COPY†`, the closure `d` of each `V_a`, and the
scalar double crossing `z(a, b)` of two strands. -/
structure OpenedGrades where
  Γ : Type
  [group : CommGroup Γ]
  [fintype : Fintype Γ]
  [decEq : DecidableEq Γ]
  grades : GradeProjectors (K.Component χ) Γ
  /-- The rank of every grade block, positive. -/
  d : ℕ
  d_pos : 0 < d
  /-- The opened labels of the component. -/
  label : Γ → K.Point
  label_injective : Function.Injective label
  /-- The grade projectors of the strand are the opened projectors. -/
  strand : ∀ a, (grades.projection a).app ((toComponent χ).obj K.openedStrand) =
    (toComponent χ).map (K.openedProjector d (label a))
  /-- The coordinate COPY and the unit of the strand are generated. -/
  copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
    F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))
  unit_mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈ F₁.homSpan .empty (.letter ())
  /-- `P̂_0 η = η`. -/
  unit_grade : K.inComponent χ (strandUnit Φ unit_mem) ≫
      (grades.projection 1).app ((toComponent χ).obj K.openedStrand) =
    K.inComponent χ (strandUnit Φ unit_mem)
  /-- `√s μ_ab` is a coisometry onto `V_(a+b)`, `μ = COPY†`. -/
  coisometry : ∀ a b,
    (Fintype.card Γ : ℂ) • ((K.componentDagger χ).adjoint
        (((grades.projection a).app ((toComponent χ).obj K.openedStrand) ⊗ₘ
          (grades.projection b).app ((toComponent χ).obj K.openedStrand)) ≫
            (K.componentDagger χ).adjoint (K.inComponent χ (strandCopy Φ copy_mem))) ≫
      (((grades.projection a).app ((toComponent χ).obj K.openedStrand) ⊗ₘ
          (grades.projection b).app ((toComponent χ).obj K.openedStrand)) ≫
            (K.componentDagger χ).adjoint (K.inComponent χ (strandCopy Φ copy_mem)))) =
      (grades.projection (a * b)).app ((toComponent χ).obj K.openedStrand)
  /-- Each `V_a` has closure `d`. -/
  closure : ∀ a, K.inComponent χ (strandCup Φ) ≫
      ((grades.projection a).app ((toComponent χ).obj K.openedStrand) ▷
        (toComponent χ).obj K.openedStrand) ≫ (K.componentDagger χ).adjoint (K.inComponent χ (strandCup Φ)) =
    (d : ℂ) • 𝟙 _
  /-- The scalars of the double crossing. -/
  z : Γ → Γ → ℂ
  /-- The double crossing of two strands is the scalar `z(a, b)` on `V_a V_b`. -/
  monodromy : ∀ a b,
    ((grades.projection a).app ((toComponent χ).obj K.openedStrand) ⊗ₘ
        (grades.projection b).app ((toComponent χ).obj K.openedStrand)) ≫
      (β_ _ _).hom ≫ (β_ _ _).hom =
    z a b • ((grades.projection a).app ((toComponent χ).obj K.openedStrand) ⊗ₘ
        (grades.projection b).app ((toComponent χ).obj K.openedStrand))

end Grades

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
