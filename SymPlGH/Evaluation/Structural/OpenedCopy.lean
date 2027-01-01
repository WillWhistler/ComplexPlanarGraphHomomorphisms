module

public import SymPlGH.Evaluation.Structural.OpenedStatements
public import SymPlGH.Evaluation.Structural.RangeRead

/-!
# COPY on the component

Theorem 17.5: the coordinate COPY of the strand is coassociative.
The maps of ranges reach a unit component through the inclusion of the opening, which is strict
monoidal, followed by the quotient functor, which is strict monoidal; so the identity of ranges
passes to the component.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames
open Matrix OrderedCoordinateMatrix
open scoped Kronecker

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁}

/-- The copy matrix is coassociative. -/
theorem copyMatrix_coassoc_assoc (ι : Type) [Fintype ι] [DecidableEq ι] :
    ofEquiv (Equiv.prodAssoc ι ι ι) * ((copyMatrix ι ⊗ₖ (1 : Matrix ι ι ℂ)) * copyMatrix ι) =
      ((1 : Matrix ι ι ℂ) ⊗ₖ copyMatrix ι) * copyMatrix ι := by
  ext ⟨i, j, k⟩ l
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, copyMatrix, ofEquiv_apply,
    Matrix.one_apply, Equiv.prodAssoc_apply, Prod.mk.injEq]
  by_cases h1 : i = j <;> by_cases h2 : j = k <;> by_cases h3 : k = l <;>
    simp [h1, h2, h3, ite_and, Finset.sum_ite_eq']
  all_goals grind

/-- **COPY is coassociative** as a map of ranges. -/
theorem strandCopy_coassoc (mem : copyMatrix (Fin (F₁.dim ())) ∈
    F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))) :
    strandCopy Φ mem ≫ strandCopy Φ mem ▷ Φ.strandRange ≫ (α_ _ _ _).hom =
      strandCopy Φ mem ≫ Φ.strandRange ◁ strandCopy Φ mem := by
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_comp, TypedFamily.rread_comp, TypedFamily.rread_comp,
    TypedFamily.rread_whiskerRight, TypedFamily.rread_whiskerLeft, TypedFamily.rread_associator_hom,
    Obj.read_comp, Obj.read_associator_hom]
  have h1 : Φ.rread (strandCopy Φ mem) = copyMatrix (Fin (F₁.dim ())) := rfl
  have h3 : Obj.read Φ.strandRange.obj.p = 1 := rfl
  have h4 : Obj.read ((Φ.strandRange ⊗ Φ.strandRange) ⊗ Φ.strandRange).obj.p = 1 := by
    change (Obj.read Φ.strandRange.obj.p ⊗ₖ Obj.read Φ.strandRange.obj.p) ⊗ₖ
      Obj.read Φ.strandRange.obj.p = 1
    rw [h3, one_kronecker_one, one_kronecker_one]
  rw [h1, h3, h4]
  erw [Matrix.mul_one, Matrix.mul_assoc]
  exact copyMatrix_coassoc_assoc _

namespace CodeOpeningData

variable {Kin : Structural.CodeOpeningInput Φ.passage} (K : CodeOpeningData Φ Kin)

/-- The monoidal structure on `K.Opened₁`. -/
local instance copyInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance copyInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance copyInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

/-- Passing to the component preserves composition. -/
theorem inComponent_map_comp {X Y Z : Φ.Ranges} (f : X ⟶ Y) (g : Y ⟶ Z) :
    K.inComponent χ (f ≫ g) = K.inComponent χ f ≫ K.inComponent χ g := by
  rw [inComponent, inComponent, inComponent, CategoryTheory.Functor.map_comp]
  exact (toComponent χ).map_comp _ _

/-- Passing to the component preserves right whiskering. -/
theorem inComponent_whiskerRight {X Y : Φ.Ranges} (f : X ⟶ Y) (W : Φ.Ranges) :
    K.inComponent χ (f ▷ W) = K.inComponent χ f ▷ (toComponent χ).obj W :=
  congrArg (toComponent χ).map (rightWhisker_source (I := centralImage K.J) (F := K.fib) W f).symm

/-- Passing to the component preserves left whiskering. -/
theorem inComponent_whiskerLeft (W : Φ.Ranges) {X Y : Φ.Ranges} (f : X ⟶ Y) :
    K.inComponent χ (W ◁ f) = (toComponent χ).obj W ◁ K.inComponent χ f :=
  congrArg (toComponent χ).map (leftWhisker_source K.J (F := K.fib) W f).symm

/-- Passing to the component preserves the associator. -/
theorem inComponent_associator (X Y Z : Φ.Ranges) :
    K.inComponent χ (α_ X Y Z).hom =
      (α_ ((toComponent χ).obj X) ((toComponent χ).obj Y) ((toComponent χ).obj Z)).hom := rfl

/-- The dagger of the component restricts to the dagger of the ranges. -/
theorem inComponent_adjoint {X Y : Φ.Ranges} (f : X ⟶ Y) :
    (K.componentDagger χ).adjoint (K.inComponent χ f) = K.inComponent χ (Φ.rangeDagger.adjoint f) :=
  congrArg (toComponent χ).map (K.daggerFibre.daggerOpened_source f)

/-- **COPY is coassociative on the component** (for Lemma 17.16). -/
theorem copyC_coassoc (copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
    F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))) :
    K.copyC χ copy_mem ≫ K.copyC χ copy_mem ▷ K.strandC χ ≫ (α_ _ _ _).hom =
      K.copyC χ copy_mem ≫ K.strandC χ ◁ K.copyC χ copy_mem := by
  have h := congrArg (K.inComponent χ) (strandCopy_coassoc (Φ := Φ) copy_mem)
  rw [inComponent_map_comp, inComponent_map_comp, inComponent_map_comp, inComponent_whiskerRight,
    inComponent_whiskerLeft, inComponent_associator] at h
  exact h

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
