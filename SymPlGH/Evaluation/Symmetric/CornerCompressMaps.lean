module

public import SymPlGH.Decision.Spaces.Pair.CornerRemainders

/-!
# Compression of maps to the corner of a unit projection

See Lemmas 43.6 and 17.16. The compression
`cmpMap o w = ι_Y^† w ι_X` of maps between self-adjoint ranges to the corner of a self-adjoint idempotent `o` of the
unit is a linear dagger functor: it preserves composition (`cmpMap_comp`), identities (`cmpMap_id`), adjoints
(`cmpMap_adjoint`), sums and scalars, and it is natural for the inclusion through the middle unit
(`cmpTensorIncl_natural`). The compressed product `cmpTensorIncl ≫ cmpMap μ` (`cmpMul`) and unit
`cmpUnitMap^† ≫ cmpMap η` (`cmpUnit`) are absorbed by the compression of an isometry whose range absorbs `μ` and
`η` (`cmpMul_absorb`, `cmpUnit_absorb`). A resolution of a range by labels compresses to a resolution of its
compression (`finiteResolution_cmp`).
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

/-- **Compression preserves composition.** -/
theorem cmpMap_comp {X Y Z : TargetRanges d} (f : X ⟶ Y) (g : Y ⟶ Z) :
    cmpMap o (f ≫ g) = cmpMap o f ≫ cmpMap o g := by
  apply ObjectProperty.hom_ext
  change cmpι o X ≫ (f ≫ g) ≫ (Dk).adjoint (cmpι o Z) =
    (cmpι o X ≫ f ≫ (Dk).adjoint (cmpι o Y)) ≫ (cmpι o Y ≫ g ≫ (Dk).adjoint (cmpι o Z))
  simp only [Category.assoc]
  rw [← Category.assoc ((Dk).adjoint (cmpι o Y)), cmpι_proj, ← Category.assoc f (cproj o Y), ← cproj_natural f,
    ← Category.assoc (cmpι o X) (cproj o X ≫ f), ← Category.assoc (cmpι o X) (cproj o X), cmpι_cproj]
  simp only [Category.assoc]

/-- **Compression preserves identities.** -/
theorem cmpMap_id (X : TargetRanges d) : cmpMap o (𝟙 X) = 𝟙 (cmp o X) := by
  apply ObjectProperty.hom_ext
  change cmpι o X ≫ 𝟙 X ≫ (Dk).adjoint (cmpι o X) = 𝟙 (cmpRange o X)
  rw [Category.id_comp, cmpι_iso]

/-- **Compression preserves adjoints.** -/
theorem cmpMap_adjoint {X Y : TargetRanges d} (f : X ⟶ Y) :
    (Corner.dagger (d := d) (o := o)).adjoint (cmpMap o f) = cmpMap o ((Dk).adjoint f) := by
  apply ObjectProperty.hom_ext
  change (Dk).adjoint (cmpι o X ≫ f ≫ (Dk).adjoint (cmpι o Y)) =
    cmpι o Y ≫ (Dk).adjoint f ≫ (Dk).adjoint (cmpι o X)
  rw [(Dk).adjoint_comp, (Dk).adjoint_comp, (Dk).adjoint_adjoint, Category.assoc]

/-- Compression is additive. -/
theorem cmpMap_add {X Y : TargetRanges d} (f g : X ⟶ Y) : cmpMap o (f + g) = cmpMap o f + cmpMap o g := by
  apply ObjectProperty.hom_ext
  change cmpι o X ≫ (f + g) ≫ (Dk).adjoint (cmpι o Y) =
    cmpι o X ≫ f ≫ (Dk).adjoint (cmpι o Y) + cmpι o X ≫ g ≫ (Dk).adjoint (cmpι o Y)
  rw [Preadditive.add_comp, Preadditive.comp_add]

/-- Compression preserves zero. -/
theorem cmpMap_zero (X Y : TargetRanges d) : cmpMap o (0 : X ⟶ Y) = 0 := by
  apply ObjectProperty.hom_ext
  change cmpι o X ≫ (0 : X ⟶ Y) ≫ (Dk).adjoint (cmpι o Y) = 0
  rw [Limits.zero_comp, Limits.comp_zero]

/-- Compression is additive over finite sums. -/
theorem cmpMap_sum {X Y : TargetRanges d} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    cmpMap o (∑ i ∈ s, f i) = ∑ i ∈ s, cmpMap o (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, cmpMap_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cmpMap_add, ih]

/-- **The inclusion through the middle unit is natural.** -/
theorem cmpTensorIncl_natural {X Y X' Y' : TargetRanges d} (f : X ⟶ X') (g : Y ⟶ Y') :
    (cmpMap o f ⊗ₘ cmpMap o g) ≫ cmpTensorIncl o X' Y' = cmpTensorIncl o X Y ≫ cmpMap o (f ⊗ₘ g) := by
  apply ObjectProperty.hom_ext
  change ((cmpι o X ≫ f ≫ (Dk).adjoint (cmpι o X')) ⊗ₘ (cmpι o Y ≫ g ≫ (Dk).adjoint (cmpι o Y'))) ≫
      (cmpι o X' ⊗ₘ cmpι o Y') ≫ (Dk).adjoint (cmpι o (X' ⊗ Y')) =
    ((cmpι o X ⊗ₘ cmpι o Y) ≫ (Dk).adjoint (cmpι o (X ⊗ Y))) ≫
      cmpι o (X ⊗ Y) ≫ (f ⊗ₘ g) ≫ (Dk).adjoint (cmpι o (X' ⊗ Y'))
  rw [← Category.assoc, tensorHom_comp_tensorHom]
  simp only [Category.assoc, cmpι_proj]
  rw [← cproj_natural f, ← cproj_natural g, ← Category.assoc (cmpι o X) (cproj o X), cmpι_cproj,
    ← Category.assoc (cmpι o Y) (cproj o Y), cmpι_cproj, ← tensorHom_comp_tensorHom,
    ← Category.assoc ((Dk).adjoint (cmpι o (X ⊗ Y))), cmpι_proj, ← Category.assoc (cmpι o X ⊗ₘ cmpι o Y),
    cmpι_tensor_cproj_both]
  simp only [Category.assoc]

variable (o) in
/-- **The compressed product**: the inclusion through the middle unit, then the compression of `μ`. -/
def cmpMul {W : TargetRanges d} (μ : W ⊗ W ⟶ W) : cmp o W ⊗ cmp o W ⟶ cmp o W :=
  cmpTensorIncl o W W ≫ cmpMap o μ

variable (o) in
/-- **The compressed unit.** -/
def cmpUnit {W : TargetRanges d} (η : 𝟙_ (TargetRanges d) ⟶ W) : 𝟙_ (Corner d o) ⟶ cmp o W :=
  (Corner.dagger (d := d) (o := o)).adjoint (cmpUnitMap (d := d) o) ≫ cmpMap o η

/-- **The compression of an isometry whose range absorbs a product absorbs the compressed product.** -/
theorem cmpMul_absorb {N W : TargetRanges d} (ι : N ⟶ W) (μ : W ⊗ W ⟶ W)
    (hmul : (ι ⊗ₘ ι) ≫ μ ≫ (Dk).adjoint ι ≫ ι = (ι ⊗ₘ ι) ≫ μ) :
    (cmpMap o ι ⊗ₘ cmpMap o ι) ≫ cmpMul o μ ≫ (Corner.dagger (d := d) (o := o)).adjoint (cmpMap o ι) ≫
      cmpMap o ι = (cmpMap o ι ⊗ₘ cmpMap o ι) ≫ cmpMul o μ := by
  have hn := cmpTensorIncl_natural (o := o) ι ι
  rw [cmpMul, cmpMap_adjoint]
  simp only [Category.assoc]
  rw [← cmpMap_comp ((Dk).adjoint ι) ι, ← cmpMap_comp μ, reassoc_of% hn, reassoc_of% hn, ← cmpMap_comp,
    ← cmpMap_comp, hmul]

/-- **The compression of an isometry whose range absorbs a unit absorbs the compressed unit.** -/
theorem cmpUnit_absorb {N W : TargetRanges d} (ι : N ⟶ W) (η : 𝟙_ (TargetRanges d) ⟶ W)
    (hunit : η ≫ (Dk).adjoint ι ≫ ι = η) :
    cmpUnit o η ≫ (Corner.dagger (d := d) (o := o)).adjoint (cmpMap o ι) ≫ cmpMap o ι = cmpUnit o η := by
  rw [cmpUnit, cmpMap_adjoint, Category.assoc, ← cmpMap_comp, ← cmpMap_comp, hunit]

/-- **The square of an arrow out of the unit of the corner, read on the unit**: if `g g† = c` then
`(ι^† g)(ι^† g)^†` is `c o` on the underlying unit. -/
theorem unitι_square_underlying {Y : Corner d o} (g : 𝟙_ (Corner d o) ⟶ Y) (c : ℂ)
    (hg : g ≫ (Corner.dagger (d := d) (o := o)).adjoint g = c • 𝟙 _) :
    DaggerKaroubi.underlying _ ((((Dk).adjoint (unitι o) ≫ g.hom) ≫
      (Dk).adjoint ((Dk).adjoint (unitι o) ≫ g.hom))) = c • o := by
  have e : g.hom ≫ (Dk).adjoint g.hom = c • 𝟙 _ := congrArg (fun k => k.hom) hg
  rw [(Dk).adjoint_comp, (Dk).adjoint_adjoint, Category.assoc, ← Category.assoc g.hom, e, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, unitι_proj]
  rfl

/-- **An arrow between isometric inclusions vanishes when its conjugate does.** -/
theorem eq_zero_of_conj_isometries {A A' B B' : TargetRanges d} (i : A' ⟶ A) (k : B' ⟶ B) (h : A' ⟶ B')
    (hi : i ≫ (Dk).adjoint i = 𝟙 _) (hk : k ≫ (Dk).adjoint k = 𝟙 _) (h0 : (Dk).adjoint i ≫ h ≫ k = 0) : h = 0 := by
  calc h = i ≫ ((Dk).adjoint i ≫ h ≫ k) ≫ (Dk).adjoint k := by
        rw [Category.assoc, Category.assoc, hk, Category.comp_id, ← Category.assoc, hi, Category.id_comp]
    _ = 0 := by rw [h0, Limits.zero_comp, Limits.comp_zero]

/-- **A resolution compresses to the corner**, through identifications of the compressed labels. -/
theorem finiteResolution_cmp {I : Type*} {L : I → TargetRanges d} {L' : I → Corner d o} {X : TargetRanges d}
    (r : FiniteResolution L X) (φ : ∀ i, cmp o (L i) ≅ L' i) : FiniteResolution L' (cmp o X) := by
  obtain ⟨n, j, p, e, total⟩ := r
  refine ⟨n, j, fun i => cmpMap o (p i) ≫ (φ (j i)).hom, fun i => (φ (j i)).inv ≫ cmpMap o (e i), ?_⟩
  calc ∑ i, (cmpMap o (p i) ≫ (φ (j i)).hom) ≫ (φ (j i)).inv ≫ cmpMap o (e i)
      = ∑ i, cmpMap o (p i ≫ e i) := Finset.sum_congr rfl fun i _ => by
        rw [Category.assoc, Iso.hom_inv_id_assoc, cmpMap_comp]
    _ = 𝟙 _ := by rw [← cmpMap_sum, total, cmpMap_id]

end SymPlGH.Evaluation.Symmetric
