module

public import SymPlGH.Literature.CompactOpeningStructuralPointed
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks

/-!
# Structural grades from natural projectors

Orthogonal natural grade projectors yield homogeneous summands. The
tensor support law gives grade multiplication, and applying naturality
to coevaluation gives grade inversion on duals.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open scoped Classical

universe u v w

/-- The finite natural grade projectors and their tensor support law. -/
structure GradeProjectors (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] (Γ : Type w) [Group Γ] [Fintype Γ] where
  projection : Γ → (𝟭 C ⟶ 𝟭 C)
  idempotent : ∀ X g, (projection g).app X ≫ (projection g).app X = (projection g).app X
  orthogonal : ∀ X {g h}, g ≠ h → (projection g).app X ≫ (projection h).app X = 0
  total : ∀ X, ∑ g, (projection g).app X = 𝟙 X
  unit : (projection 1).app (𝟙_ C) = 𝟙 _
  tensor : ∀ X Y g h, ((projection g).app X ⊗ₘ (projection h).app Y) ≫
      (projection (g * h)).app (X ⊗ Y) = (projection g).app X ⊗ₘ (projection h).app Y

namespace GradeProjectors

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
variable {Γ : Type w} [Group Γ] [Fintype Γ] (D : GradeProjectors C Γ)

/-- Homogeneous objects are those on which one grade projector is the identity. -/
def Homogeneous (X : C) (g : Γ) : Prop := (D.projection g).app X = 𝟙 X

/-- The projector for any other grade vanishes on a homogeneous object. -/
theorem other_zero {X : C} {g h : Γ} (hom : D.Homogeneous X g) (ne : h ≠ g) :
    (D.projection h).app X = 0 := by
  have balance := D.orthogonal X ne.symm
  change (D.projection g).app X = 𝟙 X at hom
  rw [hom] at balance
  change 𝟙 X ≫ (D.projection h).app X = 0 at balance
  simpa only [Category.id_comp] using balance

/-- Natural projectors preserve homogeneity of retracts. -/
theorem retract {X Y : C} {g : Γ} (i : X ⟶ Y) (p : Y ⟶ X) (split : i ≫ p = 𝟙 X)
    (hY : D.Homogeneous Y g) : D.Homogeneous X g := by
  change (D.projection g).app Y = 𝟙 Y at hY
  have natural := (D.projection g).naturality i
  change i ≫ (D.projection g).app Y = (D.projection g).app X ≫ i at natural
  rw [hY, Category.comp_id] at natural
  let q : X ⟶ X := (D.projection g).app X
  have comp : (q ≫ i) ≫ p = i ≫ p := (congrArg (fun f : X ⟶ Y => f ≫ p) natural).symm
  rw [Category.assoc q i p, split, Category.comp_id q] at comp
  exact comp

/-- A nonzero homogeneous object has a unique grade. -/
theorem unique {X : C} {g h : Γ} (live : 𝟙 X ≠ 0) (hg : D.Homogeneous X g)
    (hh : D.Homogeneous X h) : g = h := by
  by_contra ne
  exact live (hh.symm.trans (D.other_zero hg (fun eq => ne eq.symm)))

/-- Tensor multiplication of homogeneous objects follows from projector support. -/
theorem tensor_homogeneous {X Y : C} {g h : Γ} (hg : D.Homogeneous X g)
    (hh : D.Homogeneous Y h) : D.Homogeneous (X ⊗ Y) (g * h) := by
  change (D.projection g).app X = 𝟙 X at hg
  change (D.projection h).app Y = 𝟙 Y at hh
  have tensor := D.tensor X Y g h
  rw [hg, hh] at tensor
  change (𝟙 X ⊗ₘ 𝟙 Y) ≫ (D.projection (g * h)).app (X ⊗ Y) = 𝟙 X ⊗ₘ 𝟙 Y at tensor
  rw [id_tensorHom_id, Category.id_comp] at tensor
  exact tensor

section Duals

variable [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]

/-- The dual has inverse grade by naturality of coevaluation and the snake equation. -/
theorem leftDual_homogeneous {X : C} {g : Γ} (hom : D.Homogeneous X g) :
    D.Homogeneous (ᘁ X) g⁻¹ := by
  let Y : C := ᘁ X
  change (D.projection g).app X = 𝟙 X at hom
  have vanish (h : Γ) (ne : h ≠ g⁻¹) : (D.projection h).app Y = 0 := by
    let f := η_ Y X ≫ (D.projection h).app Y ▷ X
    have tensorSupport : ((D.projection h).app Y ▷ X) ≫ (D.projection (h * g)).app (Y ⊗ X) =
        (D.projection h).app Y ▷ X := by
      have tensor := D.tensor Y X h g
      rw [hom] at tensor
      change ((D.projection h).app Y ⊗ₘ 𝟙 X) ≫ (D.projection (h * g)).app (Y ⊗ X) =
        (D.projection h).app Y ⊗ₘ 𝟙 X at tensor
      rwa [tensorHom_id] at tensor
    have fixed : f ≫ (D.projection (h * g)).app (Y ⊗ X) = f := by
      dsimp only [f]
      rw [Category.assoc, tensorSupport]
    have degreeNe : h * g ≠ 1 := by
      intro eq
      apply ne
      calc
        h = (h * g) * g⁻¹ := by simp [mul_assoc]
        _ = g⁻¹ := by rw [eq, one_mul]
    have natural := (D.projection (h * g)).naturality f
    change f ≫ (D.projection (h * g)).app (Y ⊗ X) = (D.projection (h * g)).app (𝟙_ C) ≫ f at natural
    rw [fixed, D.other_zero D.unit degreeNe, Limits.zero_comp] at natural
    have bent := congrArg (unitPairHomLeft X Y) natural
    rw [map_zero] at bent
    change (λ_ Y).inv ≫ (tensorRightHomEquiv (𝟙_ C) Y X Y).symm
      (η_ Y X ≫ (D.projection h).app Y ▷ X) = 0 at bent
    rwa [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight, Iso.inv_hom_id_assoc] at bent
  have sum := D.total Y
  rw [Fintype.sum_eq_single g⁻¹ (fun h ne => vanish h ne)] at sum
  exact sum

end Duals

/-- A simultaneous choice of the actual grade summands and maps. -/
structure Split (X : C) where
  obj : Γ → C
  into : ∀ g, obj g ⟶ X
  out : ∀ g, X ⟶ obj g
  diagonal : ∀ g, into g ≫ out g = 𝟙 _
  read : ∀ g, out g ≫ into g = (D.projection g).app X

/-- All natural grade projectors split in an idempotent-complete category. -/
theorem exists_split [IsIdempotentComplete C] (X : C) : Nonempty (D.Split X) := by
  have split (g : Γ) := IsIdempotentComplete.idempotents_split X _ (D.idempotent X g)
  choose Y i p ip pi using split
  exact ⟨⟨Y, i, p, ip, pi⟩⟩

namespace Split

variable {D} {X : C} (S : D.Split X)

private theorem into_proj (g : Γ) : S.into g ≫ (D.projection g).app X = S.into g := by
  rw [← S.read, ← Category.assoc, S.diagonal, Category.id_comp]

private theorem proj_out (g : Γ) : (D.projection g).app X ≫ S.out g = S.out g := by
  rw [← S.read, Category.assoc, S.diagonal, Category.comp_id]

/-- A split projector represents an object in its own grade. -/
theorem homogeneous (g : Γ) : D.Homogeneous (S.obj g) g := by
  have natural := (D.projection g).naturality (S.into g)
  change S.into g ≫ (D.projection g).app X = (D.projection g).app (S.obj g) ≫ S.into g at natural
  rw [S.into_proj] at natural
  let q : S.obj g ⟶ S.obj g := (D.projection g).app (S.obj g)
  have comp : (q ≫ S.into g) ≫ S.out g = S.into g ≫ S.out g :=
    (congrArg (fun f : S.obj g ⟶ X => f ≫ S.out g) natural).symm
  rw [Category.assoc q (S.into g) (S.out g), S.diagonal, Category.comp_id q] at comp
  exact comp

/-- Distinct grade summands have orthogonal inclusion and projection. -/
theorem offDiagonal {g h : Γ} (ne : g ≠ h) : S.into g ≫ S.out h = 0 := by
  calc
    _ = (S.into g ≫ (D.projection g).app X) ≫ ((D.projection h).app X ≫ S.out h) := by
      rw [S.into_proj, S.proj_out]
    _ = 0 := by
      rw [Category.assoc, ← Category.assoc ((D.projection g).app X), D.orthogonal X ne,
        Limits.zero_comp, Limits.comp_zero]

/-- The grade summands add to the identity. -/
theorem total : ∑ g, S.out g ≫ S.into g = 𝟙 X := by
  simpa only [S.read] using D.total X

/-- The projector splitting is a finite biproduct decomposition of the object. -/
noncomputable def decomposition :
    FiniteDecomposition (fun Y : {Y : C // ∃ g, D.Homogeneous Y g} => Y.val) X (Fintype.card Γ) where
  label j := ⟨S.obj ((Fintype.equivFin Γ).symm j), _, S.homogeneous _⟩
  into j := S.into ((Fintype.equivFin Γ).symm j)
  out j := S.out ((Fintype.equivFin Γ).symm j)
  diagonal j := S.diagonal ((Fintype.equivFin Γ).symm j)
  offDiagonal _ _ ne := S.offDiagonal (fun eq => ne ((Fintype.equivFin Γ).symm.injective eq))
  total := ((Fintype.equivFin Γ).symm.sum_comp (fun g => S.out g ≫ S.into g)).trans S.total

end Split

variable [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]
  [IsIdempotentComplete C]

/-- Natural grade projectors yield all the structural grading data of Lemma 17.16. -/
noncomputable def toStructuralGrading : StructuralGrading C Γ where
  homogeneous := D.Homogeneous
  unit := D.unit
  tensor := D.tensor_homogeneous
  leftDual := D.leftDual_homogeneous
  retract := D.retract
  unique := D.unique
  split X := (D.exists_split X).some.decomposition.resolution

variable [BraidedCategory C]

omit [MonoidalLinear ℂ C] [LeftRigidCategory C] [IsIdempotentComplete C] in
/-- The projector formula for monodromy reads a single coefficient on any
two homogeneous objects. -/
theorem scalar_monodromy_of_sum (phase : Γ → Γ → ℂ)
    (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
      ∑ g, ∑ h, phase g h • ((D.projection g).app X ⊗ₘ (D.projection h).app Y))
    {X Y : C} {g h : Γ} (hx : D.Homogeneous X g) (hy : D.Homogeneous Y h) :
    (β_ X Y).hom ≫ (β_ Y X).hom = phase g h • 𝟙 (X ⊗ Y) := by
  have zeroX (a : Γ) (ne : a ≠ g) :
      ∑ b, phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y) = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    rw [D.other_zero hx ne]
    exact (congrArg (fun f : X ⊗ Y ⟶ X ⊗ Y => phase a b • f)
      (MonoidalPreadditive.zero_tensor ((D.projection b).app Y))).trans (smul_zero _)
  have zeroY (b : Γ) (ne : b ≠ h) :
      phase g b • ((D.projection g).app X ⊗ₘ (D.projection b).app Y) = 0 := by
    rw [D.other_zero hy ne]
    exact (congrArg (fun f : X ⊗ Y ⟶ X ⊗ Y => phase g b • f)
      (MonoidalPreadditive.tensor_zero ((D.projection g).app X))).trans (smul_zero _)
  rw [monodromy, Fintype.sum_eq_single g zeroX, Fintype.sum_eq_single h zeroY]
  change (D.projection g).app X = 𝟙 X at hx
  change (D.projection h).app Y = 𝟙 Y at hy
  rw [hx, hy]
  exact congrArg (fun f : X ⊗ Y ⟶ X ⊗ Y => phase g h • f) (id_tensorHom_id (X₁ := X) (X₂ := Y))

/-- A balanced twist and the actual projector monodromy formula assemble
the scalar balanced grading used by structural pointedness. -/
noncomputable def balancedOfMonodromySum (twist : 𝟭 C ⟶ 𝟭 C)
    (twistUnit : twist.app (𝟙_ C) = 𝟙 _)
    (twistTensor : ∀ X Y, twist.app (X ⊗ Y) =
      ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (twist.app X ⊗ₘ twist.app Y))
    (phase : Γ → Γ → ℂ) (phaseUnit : ∀ g, phase 1 g = 1)
    (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
      ∑ g, ∑ h, phase g h • ((D.projection g).app X ⊗ₘ (D.projection h).app Y)) :
    D.toStructuralGrading.Balanced where
  twist := twist
  twist_unit := twistUnit
  tensor_twist := twistTensor
  phase := phase
  phase_unit := phaseUnit
  monodromy := D.scalar_monodromy_of_sum phase monodromy

end GradeProjectors
end SymPlGH.CompactOpening
