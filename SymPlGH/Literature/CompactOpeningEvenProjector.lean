module

public import SymPlGH.Literature.CompactOpeningGradeProjectors

/-!
# The original even neutral projector

On the neutral summand the twist squares to the identity. The positive
spectral projection, precomposed with the neutral projection, selects an
actual even neutral summand of the source object.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening.GradeProjectors

open CategoryTheory MonoidalCategory

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
variable {Γ : Type w} [Group Γ] [Fintype Γ] (D : GradeProjectors C Γ)
variable (twist : 𝟭 C ⟶ 𝟭 C)

/-- On the image of the neutral projector, the twist square is the identity. -/
theorem neutralProjector_twistSquare [IsIdempotentComplete C]
    (square : ∀ X, D.Homogeneous X 1 → twist.app X ≫ twist.app X = 𝟙 X) (X : C) :
    (D.projection 1).app X ≫ twist.app X ≫ twist.app X = (D.projection 1).app X := by
  let S := (D.exists_split X).some
  let Y := S.obj 1
  let i : Y ⟶ X := S.into 1
  let r : X ⟶ Y := S.out 1
  let t : X ⟶ X := twist.app X
  let u : Y ⟶ Y := twist.app Y
  have slides : i ≫ t = u ≫ i := twist.naturality i
  have slideSquare : i ≫ t ≫ t = i := by
    rw [← Category.assoc i t t, slides, Category.assoc u i t, slides, ← Category.assoc u u i]
    rw [show u ≫ u = 𝟙 Y from square Y (S.homogeneous 1), Category.id_comp]
  change (D.projection 1).app X ≫ t ≫ t = (D.projection 1).app X
  rw [← S.read 1]
  change (r ≫ i) ≫ t ≫ t = r ≫ i
  rw [Category.assoc r i, slideSquare]

variable [Linear ℂ C]

/-- The simultaneous neutral and positive-twist projector in the source. -/
def evenProjection (X : C) : X ⟶ X :=
  (2 : ℂ)⁻¹ • ((D.projection 1).app X + (D.projection 1).app X ≫ twist.app X)

variable [IsIdempotentComplete C]

/-- The even projector is idempotent and factors through both fixed parts. -/
theorem evenProjection_properties
    (square : ∀ X, D.Homogeneous X 1 → twist.app X ≫ twist.app X = 𝟙 X) (X : C) :
    D.evenProjection twist X ≫ (D.projection 1).app X = D.evenProjection twist X ∧
      D.evenProjection twist X ≫ twist.app X = D.evenProjection twist X ∧
      D.evenProjection twist X ≫ D.evenProjection twist X = D.evenProjection twist X := by
  let p : X ⟶ X := (D.projection 1).app X
  let t : X ⟶ X := twist.app X
  let e : X ⟶ X := D.evenProjection twist X
  have idem : p ≫ p = p := D.idempotent X 1
  have commute : p ≫ t = t ≫ p := twist.naturality p
  have tt : p ≫ t ≫ t = p := D.neutralProjector_twistSquare twist square X
  have ep : e ≫ p = e := by
    change ((2 : ℂ)⁻¹ • (p + p ≫ t)) ≫ p = (2 : ℂ)⁻¹ • (p + p ≫ t)
    rw [Linear.smul_comp, Preadditive.add_comp, idem, Category.assoc p t p,
      ← commute, ← Category.assoc p p t, idem]
  have et : e ≫ t = e := by
    change ((2 : ℂ)⁻¹ • (p + p ≫ t)) ≫ t = (2 : ℂ)⁻¹ • (p + p ≫ t)
    rw [Linear.smul_comp, Preadditive.add_comp, Category.assoc p t t, tt, add_comm]
  refine ⟨ep, et, ?_⟩
  change e ≫ ((2 : ℂ)⁻¹ • (p + p ≫ t)) = e
  rw [Linear.comp_smul, Preadditive.comp_add, ← Category.assoc, ep, et, ← two_smul ℂ,
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- An actual split of the original even projector. -/
structure EvenProjectionSplit (X : C) where
  obj : C
  neutral : D.Homogeneous obj 1
  even : twist.app obj = 𝟙 obj
  into : obj ⟶ X
  out : X ⟶ obj
  diagonal : into ≫ out = 𝟙 obj
  read : out ≫ into = D.evenProjection twist X

omit [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [IsIdempotentComplete C] in
private theorem fixed_of_split {X Y : C} (t : 𝟭 C ⟶ 𝟭 C) (i : Y ⟶ X) (r : X ⟶ Y)
    (split : i ≫ r = 𝟙 Y) (fixed : i ≫ t.app X = i) : t.app Y = 𝟙 Y := by
  let u : Y ⟶ Y := t.app Y
  have natural : i ≫ t.app X = u ≫ i := t.naturality i
  have slides := natural.symm.trans fixed
  have read := congrArg (fun f : Y ⟶ X => f ≫ r) slides
  rw [Category.assoc u i, split, Category.comp_id u] at read
  exact read

/-- An idempotent-complete source splits its original even projector. -/
theorem exists_evenProjectionSplit
    (square : ∀ X, D.Homogeneous X 1 → twist.app X ≫ twist.app X = 𝟙 X) (X : C) :
    Nonempty (D.EvenProjectionSplit twist X) := by
  obtain ⟨neutral, even, idem⟩ := D.evenProjection_properties twist square X
  obtain ⟨Y, i, r, split, read⟩ :=
    IsIdempotentComplete.idempotents_split X (D.evenProjection twist X) idem
  have fixed : i ≫ D.evenProjection twist X = i := by
    rw [← read, ← Category.assoc, split, Category.id_comp]
  have fix (t : X ⟶ X) (eq : D.evenProjection twist X ≫ t = D.evenProjection twist X) : i ≫ t = i := by
    rw [← fixed, Category.assoc, eq]
  exact ⟨⟨Y,
    fixed_of_split (D.projection 1) i r split (fix _ neutral),
    fixed_of_split twist i r split (fix _ even), i, r, split, read⟩⟩

/-- The chosen factor of an original object supported by its even projector. -/
def evenProjectionSplit
    (square : ∀ X, D.Homogeneous X 1 → twist.app X ≫ twist.app X = 𝟙 X) (X : C) :
    D.EvenProjectionSplit twist X := (D.exists_evenProjectionSplit twist square X).some

end SymPlGH.CompactOpening.GradeProjectors
