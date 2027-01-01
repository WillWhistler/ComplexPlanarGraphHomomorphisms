module

public import SymPlGH.Literature.CompactOpeningGradeProjectors
public import SymPlGH.Literature.CompactOpeningMonoidal
public import SymPlGH.Literature.CompactOpeningDaggerDuality

/-!
# Structural natural transformations in the compact coend

A natural endomorphism passes through a pure coend coefficient when
its component on a neutral sector tensor an object is the left
whiskering of the component of that object. This applies to the grade
projectors and to the twist of transparent even sectors.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe uS vS uC vC w

section Naturality

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (I : S ⥤ C) [I.OplaxMonoidal] (F : S ⥤ ModuleCat.{0} ℂ) [F.LaxMonoidal]

/-- A natural transformation that passes the sectors descends to all algebraic coend arrows. -/
noncomputable def openedNaturalEnd (t : 𝟭 C ⟶ 𝟭 C)
    (passes : ∀ A X, t.app (I.obj A ⊗ X) = I.obj A ◁ t.app X) :
    𝟭 (Opened I F) ⟶ 𝟭 (Opened I F) where
  app X := source (t.app (show C from X))
  naturality {X Y} f := by
    let X₀ : C := X
    let Y₀ : C := Y
    change comp (X := X₀) (Y := Y₀) f (source (t.app Y₀)) = comp (source (t.app X₀)) f
    induction f using hom_induction with
    | zero => simp
    | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
    | pure A s x =>
      rw [comp_of_source, comp_source_of, ← passes]
      exact congrArg (fun r => of A r x) (t.naturality s)

end Naturality

namespace GradeProjectors

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]
variable {Γ : Type w} [Group Γ] [Fintype Γ] (D : GradeProjectors C Γ)

/-- Tensoring on the left by a neutral object leaves every grade projector on
its right factor. This follows already from tensor support and orthogonality. -/
theorem neutral_leftWhisker {A : C} (neutral : D.Homogeneous A 1) (X : C) (g : Γ) :
    (D.projection g).app (A ⊗ X) = A ◁ (D.projection g).app X := by
  change (D.projection 1).app A = 𝟙 A at neutral
  let p (h : Γ) : A ⊗ X ⟶ A ⊗ X := A ◁ (D.projection h).app X
  let r (h : Γ) : A ⊗ X ⟶ A ⊗ X := (D.projection h).app (A ⊗ X)
  have fixed (h : Γ) : p h ≫ r h = p h := by
    have tensor := D.tensor A X 1 h
    rw [neutral, one_mul] at tensor
    change (𝟙 A ⊗ₘ (D.projection h).app X) ≫ r h = 𝟙 A ⊗ₘ (D.projection h).app X at tensor
    rw [id_tensorHom] at tensor
    exact tensor
  have vanish (h : Γ) (ne : h ≠ g) : p h ≫ r g = 0 := by
    rw [← fixed h, Category.assoc]
    change p h ≫ ((D.projection h).app (A ⊗ X) ≫ (D.projection g).app (A ⊗ X)) = 0
    rw [D.orthogonal (A ⊗ X) ne, Limits.comp_zero]
  have total : ∑ h, p h = 𝟙 (A ⊗ X) := by
    calc
      _ = A ◁ (∑ h, (D.projection h).app X) := (Functor.map_sum (tensorLeft A) _ _).symm
      _ = _ := by rw [D.total X]; exact (tensorLeft A).map_id X
  change r g = p g
  calc
    _ = (∑ h, p h) ≫ r g := by rw [total, Category.id_comp]
    _ = ∑ h, p h ≫ r g := Preadditive.sum_comp _ _ _
    _ = p g := (Fintype.sum_eq_single g vanish).trans (fixed g)

end GradeProjectors

section OpenedProjectors

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (J : S ⥤ Center C) [J.Braided] (F : S ⥤ ModuleCat.{0} ℂ) [F.LaxBraided]

local notation "IC" => centralImage J
local notation "O" => Opened IC F
local notation "inc" => inclusion IC F

/-- The monoidal structure on `O`. -/
noncomputable local instance structuralOpenedMonoidal : MonoidalCategory O := monoidalOpened J F
/-- `inc` is a monoidal functor. -/
noncomputable local instance structuralOpenedInclusionMonoidal : (inc).Monoidal := inclusionMonoidal J F

variable {Γ : Type w} [Group Γ] [Fintype Γ] (D : GradeProjectors C Γ)

/-- The same natural grade projectors act on the algebraic coend, with their
full finite tensor support laws. -/
noncomputable def GradeProjectors.opened (neutral : ∀ A : S, D.Homogeneous ((IC).obj A) 1) :
    GradeProjectors O Γ where
  projection g := openedNaturalEnd IC F (D.projection g)
    (fun A X => D.neutral_leftWhisker (neutral A) X g)
  idempotent X g := by
    let X₀ : C := X
    change comp (source (I := IC) (F := F) ((D.projection g).app X₀))
      (source ((D.projection g).app X₀)) = source ((D.projection g).app X₀)
    rw [source_comp, D.idempotent]
  orthogonal X {g h} ne := by
    let X₀ : C := X
    change comp (source (I := IC) (F := F) ((D.projection g).app X₀))
      (source ((D.projection h).app X₀)) = 0
    rw [source_comp, D.orthogonal X₀ ne]
    exact (inc).map_zero X₀ X₀
  total X := by
    let X₀ : C := X
    change ∑ g, (inc).map ((D.projection g).app X₀) = (inc).map (𝟙 X₀)
    rw [← (inc).map_sum (fun g => (D.projection g).app X₀), D.total]
  unit := congrArg (source (I := IC) (F := F)) D.unit
  tensor X Y g h := by
    let X₀ : C := X
    let Y₀ : C := Y
    change comp (tensorArrow J (source (I := IC) (F := F) ((D.projection g).app X₀))
      (source ((D.projection h).app Y₀))) (source ((D.projection (g * h)).app (X₀ ⊗ Y₀))) =
      tensorArrow J (source ((D.projection g).app X₀)) (source ((D.projection h).app Y₀))
    rw [tensorArrow_source, source_comp, D.tensor]

/-- The algebraic opening retains the source's chosen left duals. -/
@[instance_reducible]
noncomputable def openedLeftRigid [LeftRigidCategory C] : LeftRigidCategory O where
  leftDual X := by
    let X₀ : C := X
    exact { leftDual := (inc).obj (ᘁ X₀)
            exact := transportedExactPairing (I := (inc)) (ᘁ X₀) X₀ }

/-- The algebraic opening retains the source's chosen right duals. -/
@[instance_reducible]
noncomputable def openedRightRigid [RightRigidCategory C] : RightRigidCategory O where
  rightDual X := by
    let X₀ : C := X
    exact { rightDual := (inc).obj (X₀ᘁ)
            exact := transportedExactPairing (I := (inc)) X₀ (X₀ᘁ) }

variable [LeftRigidCategory C] [BraidedCategory C] {G : StructuralGrading C Γ} (T : G.Balanced)

/-- The twist on the algebraic opening, for neutral even central sectors. -/
noncomputable def openedBalancedTwist
    (neutral : ∀ A : S, G.homogeneous ((IC).obj A) 1)
    (even : ∀ A : S, T.twist.app ((IC).obj A) = 𝟙 _) : 𝟭 O ⟶ 𝟭 O :=
  openedNaturalEnd IC F T.twist (fun A X => by
    rw [T.tensor_twist, T.neutral_transparent G (neutral A) X, Category.id_comp, even]
    exact id_tensorHom ((IC).obj A) (T.twist.app X))

end OpenedProjectors
end SymPlGH.CompactOpening
