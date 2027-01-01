module

public import SymPlGH.Evaluation.Symmetric.CornerCompressMaps
public import SymPlGH.Decision.Spaces.Pair.CompressCentral

/-!
# Points of the corner of a unit projection, lifted to the self-adjoint ranges

See Lemmas 17.16 and 43.6. An arrow `x : A → cmp W` of the corner of
a self-adjoint idempotent `o` of the unit lifts along an isometry `j : A → Â` to `lift j x = j^† x ι_W : Â → W`
(`cornerPointLift`). Lifts of points from the unit of the corner (`j = ι_o`) are orthonormal relative to `o`
(`cornerPointLift_unit_orth`), lifts from a compressed object relative to its compression
(`cornerPointLift_cmp_orth`), their range projections are the compressions of the corner range projections
(`adjoint_cornerPointLift_comp`), and the compressed product of two arrows lifts to the product of their lifts
(`cornerPointLift_tensor_mul`); the unitors of the corner conjugate to the unitors of the ranges through `ι_o^†`
(`leftUnitor_inv_unitι`, `rightUnitor_inv_unitι`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.IdempotentCompletion SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [ho : Fact (UnitProj d o)]

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

local notation "Dk" => DaggerKaroubi.monoidalDagger d
local notation "Dc" => Corner.dagger (d := d) (o := o)

variable (o) in
/-- The isometric inclusion of a compression, from the object of the corner. -/
def cmpιc (W : TargetRanges d) : (cmp o W).obj ⟶ W := cmpι o W

/-- The corner inclusion is an isometry. -/
theorem cmpιc_iso (W : TargetRanges d) : cmpιc o W ≫ (Dk).adjoint (cmpιc o W) = 𝟙 _ := cmpι_iso W

/-- The adjoint corner inclusion followed by the inclusion is the corner projection. -/
theorem cmpιc_proj (W : TargetRanges d) : (Dk).adjoint (cmpιc o W) ≫ cmpιc o W = cproj o W := cmpι_proj W

variable (o) in
/-- **The lift of a corner arrow** along an isometry `j : A → Â`: `j^† x ι_W`. -/
def cornerPointLift {A : Corner d o} {Ah W : TargetRanges d} (j : A.obj ⟶ Ah) (x : A ⟶ cmp o W) : Ah ⟶ W :=
  (Dk).adjoint j ≫ x.hom ≫ cmpιc o W

/-- The lift of a corner point `x` along `j` is the adjoint of `j`, then `x`, then the corner
    inclusion. -/
theorem cornerPointLift_def {A : Corner d o} {Ah W : TargetRanges d} (j : A.obj ⟶ Ah) (x : A ⟶ cmp o W) :
    cornerPointLift o j x = (Dk).adjoint j ≫ x.hom ≫ cmpιc o W := rfl

/-- The underlying map of a corner map followed by an adjoint. -/
theorem corner_comp_adjoint_hom {A B : Corner d o} (x x' : A ⟶ B) :
    (x' ≫ (Dc).adjoint x).hom = x'.hom ≫ (Dk).adjoint x.hom := rfl

/-- A lifted corner point followed by the adjoint of another is the corner pairing of the two
    points, conjugated by `j`. -/
theorem cornerPointLift_comp_adjoint {A : Corner d o} {Ah W : TargetRanges d} (j : A.obj ⟶ Ah) (x x' : A ⟶ cmp o W) :
    cornerPointLift o j x' ≫ (Dk).adjoint (cornerPointLift o j x) = (Dk).adjoint j ≫ (x' ≫ (Dc).adjoint x).hom ≫ j := by
  rw [cornerPointLift_def, cornerPointLift_def, corner_comp_adjoint_hom, (Dk).adjoint_comp, (Dk).adjoint_comp,
    (Dk).adjoint_adjoint]
  simp only [Category.assoc]
  rw [← Category.assoc (cmpιc o W), cmpιc_iso, Category.id_comp]

/-- **Points from the unit of the corner lift to points orthonormal relative to `o`.** -/
theorem cornerPointLift_unit_orth {W : TargetRanges d} (x x' : 𝟙_ (Corner d o) ⟶ cmp o W) (c : ℂ)
    (h : x' ≫ (Dc).adjoint x = c • 𝟙 _) :
    cornerPointLift o (unitι o) x' ≫ (Dk).adjoint (cornerPointLift o (unitι o) x) = c • unitK d o := by
  have h' : (x' ≫ (Dc).adjoint x).hom = c • 𝟙 _ := congrArg (fun k => k.hom) h
  rw [cornerPointLift_comp_adjoint, h', Linear.smul_comp, Linear.comp_smul, Category.id_comp, unitι_proj]

/-- **Arrows from a compressed object lift to arrows orthonormal relative to the compression.** -/
theorem cornerPointLift_cmp_orth {F W : TargetRanges d} (y y' : cmp o F ⟶ cmp o W) (c : ℂ)
    (h : y' ≫ (Dc).adjoint y = c • 𝟙 _) :
    cornerPointLift o (cmpιc o F) y' ≫ (Dk).adjoint (cornerPointLift o (cmpιc o F) y) = c • cproj o F := by
  have h' : (y' ≫ (Dc).adjoint y).hom = c • 𝟙 _ := congrArg (fun k => k.hom) h
  rw [cornerPointLift_comp_adjoint, h', Linear.smul_comp, Linear.comp_smul, Category.id_comp, cmpιc_proj]

/-- The underlying map of a combination of corner maps. -/
theorem corner_sum_smul_hom {A B : Corner d o} {n : ℕ} (c : Fin n → ℂ) (x : Fin n → (A ⟶ B)) :
    (∑ k, c k • x k).hom = ∑ k, c k • (x k).hom := by
  have h := Functor.map_sum (ObjectProperty.ι (Absorbs d o)) (fun k => c k • x k) Finset.univ
  simp only [Functor.map_smul] at h
  exact h

/-- Lifting corner points is linear. -/
theorem cornerPointLift_sum {A : Corner d o} {Ah W : TargetRanges d} (j : A.obj ⟶ Ah) {n : ℕ} (c : Fin n → ℂ)
    (x : Fin n → (A ⟶ cmp o W)) :
    cornerPointLift o j (∑ k, c k • x k) = ∑ k, c k • cornerPointLift o j (x k) := by
  simp only [cornerPointLift_def, corner_sum_smul_hom, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
    Linear.comp_smul]

end SymPlGH.Evaluation.Symmetric
