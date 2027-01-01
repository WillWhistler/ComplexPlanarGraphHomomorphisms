module

public import SymPlGH.Evaluation.Structural.OpenedSelfDual

/-!
# Closed readings of the opened projectors

See Section 17. A map of ranges `f`, then `P̂_a ⊗ 1`, then a map of ranges
`g` is the coend arrow `√d [K, (1 ⊗ f) α⁻¹ (ρ ⊗ 1) g, p_a]` (`sandwich_of`). When that coefficient
is a multiple of the counit of the code, the counit reads `1` at every opened point and the
sandwich is a scalar (`sandwich_counit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

/-- The monoidal structure on `K.Opened₁`. -/
local instance clInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance clInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance clInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib

/-- Sandwiching the opened point map between `f` and `g` gives the opened map at that point of `f`,
    then the reader, then `g`. -/
theorem sandwich_core {X W Z : Φ.Ranges} (f : X ⟶ Φ.strandRange ⊗ W) (g : Φ.strandRange ⊗ W ⟶ Z)
    (a : K.Point) :
    (inclusion (centralImage K.J) K.fib).map f ≫
        MonoidalCategoryStruct.whiskerRight (C := K.Opened₁)
          ((of (I := centralImage K.J) (F := K.fib) K.code K.reader (K.point a) :
            CompactOpening.Hom (centralImage K.J) K.fib Φ.strandRange Φ.strandRange) :
              K.openedStrand ⟶ K.openedStrand) (W : K.Opened₁) ≫
        (inclusion (centralImage K.J) K.fib).map g =
      (of (I := centralImage K.J) (F := K.fib) K.code
        ((centralImage K.J).obj K.code ◁ f ≫
          (α_ ((centralImage K.J).obj K.code) Φ.strandRange W).inv ≫ K.reader ▷ W ≫ g) (K.point a) :
        CompactOpening.Hom (centralImage K.J) K.fib X Z) := by
  have hw : MonoidalCategoryStruct.whiskerRight (C := K.Opened₁)
      ((of (I := centralImage K.J) (F := K.fib) K.code K.reader (K.point a) :
        CompactOpening.Hom (centralImage K.J) K.fib Φ.strandRange Φ.strandRange) :
          K.openedStrand ⟶ K.openedStrand) (W : K.Opened₁) =
      (of (I := centralImage K.J) (F := K.fib) K.code
        ((α_ ((centralImage K.J).obj K.code) Φ.strandRange W).inv ≫ K.reader ▷ W) (K.point a) :
        CompactOpening.Hom (centralImage K.J) K.fib (Φ.strandRange ⊗ W) (Φ.strandRange ⊗ W)) :=
    rightWhisker_of _ _ _ _
  have h2 : ((of (I := centralImage K.J) (F := K.fib) K.code
        ((α_ ((centralImage K.J).obj K.code) Φ.strandRange W).inv ≫ K.reader ▷ W) (K.point a) :
        CompactOpening.Hom (centralImage K.J) K.fib (Φ.strandRange ⊗ W) (Φ.strandRange ⊗ W)) :
          (Φ.strandRange ⊗ W : K.Opened₁) ⟶ (Φ.strandRange ⊗ W : K.Opened₁)) ≫
        (inclusion (centralImage K.J) K.fib).map g =
      (of (I := centralImage K.J) (F := K.fib) K.code
        (((α_ ((centralImage K.J).obj K.code) Φ.strandRange W).inv ≫ K.reader ▷ W) ≫ g) (K.point a) :
        CompactOpening.Hom (centralImage K.J) K.fib (Φ.strandRange ⊗ W) Z) :=
    comp_of_source _ _ _
  have h3 : (inclusion (centralImage K.J) K.fib).map f ≫
      ((of (I := centralImage K.J) (F := K.fib) K.code
        (((α_ ((centralImage K.J).obj K.code) Φ.strandRange W).inv ≫ K.reader ▷ W) ≫ g) (K.point a) :
        CompactOpening.Hom (centralImage K.J) K.fib (Φ.strandRange ⊗ W) Z) :
          (Φ.strandRange ⊗ W : K.Opened₁) ⟶ (Z : K.Opened₁)) =
      (of (I := centralImage K.J) (F := K.fib) K.code
        ((centralImage K.J).obj K.code ◁ f ≫
          ((α_ ((centralImage K.J).obj K.code) Φ.strandRange W).inv ≫ K.reader ▷ W) ≫ g) (K.point a) :
        CompactOpening.Hom (centralImage K.J) K.fib X Z) :=
    comp_source_of _ _ _
  erw [hw, h2, h3]
  simp only [Category.assoc]
  rfl

/-- Sandwiching the opened projector between `f` and `g` gives `√d` times the opened map at that
    point of `f`, then the reader, then `g`. -/
theorem sandwich_of {X W Z : Φ.Ranges} (f : X ⟶ Φ.strandRange ⊗ W) (g : Φ.strandRange ⊗ W ⟶ Z)
    (d : ℕ) (a : K.Point) :
    (inclusion (centralImage K.J) K.fib).map f ≫ (K.openedProjector d a ▷ (W : K.Opened₁)) ≫
        (inclusion (centralImage K.J) K.fib).map g =
      ((Real.sqrt d : ℝ) : ℂ) • (of (I := centralImage K.J) (F := K.fib) K.code
        ((centralImage K.J).obj K.code ◁ f ≫
          (α_ ((centralImage K.J).obj K.code) Φ.strandRange W).inv ≫ K.reader ▷ W ≫ g) (K.point a) :
        CompactOpening.Hom (centralImage K.J) K.fib X Z) := by
  rw [openedProjector_of]
  erw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, K.sandwich_core]
  rfl

/-- The code iso followed by the counit of the code range is the counit of the code. -/
theorem codeIso_counit :
    K.codeIso.hom ≫ Φ.rangeDagger.adjoint (unitRange Φ Kin) =
      (centralImage K.J).map (K.daggerS.adjoint K.unit) ≫ η (centralImage K.J) := by
  rw [← K.unit_real, Φ.rangeDagger.adjoint_comp, Φ.rangeDagger.adjoint_comp, K.codeIso_unitary,
    K.daggerFibre.preserves, K.daggerFibre.unitUnitary, Iso.hom_inv_id_assoc]

/-- **The counit reads one at every opened point**: the coend arrow of the counit of the code is
the identity. -/
theorem of_counit (X : Φ.Ranges) (a : K.Point) :
    (of (I := centralImage K.J) (F := K.fib) K.code
      ((K.codeIso.hom ≫ Φ.rangeDagger.adjoint (unitRange Φ Kin)) ▷ X ≫ (λ_ X).hom) (K.point a) :
        CompactOpening.Hom (centralImage K.J) K.fib X X) = source (𝟙 X) := by
  rw [codeIso_counit, comp_whiskerRight, Category.assoc, of_balance, K.counit_point_vector]
  first | rw [source, sourceCoefficient, Category.comp_id] | (rw [source]; dsimp only; rw [sourceCoefficient, Category.comp_id])

/-- **A sandwich of `P̂_a` is a scalar** when its reading on the code range is a multiple `κ` of
the counit: then it is `√d κ` times the identity. -/
theorem sandwich_reading {X W : Φ.Ranges} (f : X ⟶ Φ.strandRange ⊗ W) (g : Φ.strandRange ⊗ W ⟶ X)
    (κ : ℂ) (hr : codeRange Φ Kin ◁ f ≫ (α_ (codeRange Φ Kin) Φ.strandRange W).inv ≫
      readerRange Φ Kin ▷ W ≫ g = κ • (Φ.rangeDagger.adjoint (unitRange Φ Kin) ▷ X ≫ (λ_ X).hom))
    (d : ℕ) (a : K.Point) :
    (inclusion (centralImage K.J) K.fib).map f ≫ (K.openedProjector d a ▷ (W : K.Opened₁)) ≫
        (inclusion (centralImage K.J) K.fib).map g =
      (((Real.sqrt d : ℝ) : ℂ) * κ) • 𝟙 ((inclusion (centralImage K.J) K.fib).obj X) := by
  have coef : (centralImage K.J).obj K.code ◁ f ≫
      (α_ ((centralImage K.J).obj K.code) Φ.strandRange W).inv ≫ K.reader ▷ W ≫ g =
      κ • ((K.codeIso.hom ≫ Φ.rangeDagger.adjoint (unitRange Φ Kin)) ▷ X ≫ (λ_ X).hom) := by
    rw [K.reader_real, comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
      whisker_exchange_assoc, hr, Linear.comp_smul, comp_whiskerRight, Category.assoc]
  rw [sandwich_of, coef, of_smul_left, of_counit, smul_smul]
  rfl

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

/-- If `f`, the reader and `g` read as `κ` times the counit, then sandwiching the component
    projector between `f` and `g` gives `√d * κ` times the identity. -/
theorem sandwichC_reading {X W : Φ.Ranges} (f : X ⟶ Φ.strandRange ⊗ W) (g : Φ.strandRange ⊗ W ⟶ X)
    (κ : ℂ) (hr : codeRange Φ Kin ◁ f ≫ (α_ (codeRange Φ Kin) Φ.strandRange W).inv ≫
      readerRange Φ Kin ▷ W ≫ g = κ • (Φ.rangeDagger.adjoint (unitRange Φ Kin) ▷ X ≫ (λ_ X).hom))
    (d : ℕ) (a : K.Point) :
    K.inComponent χ f ≫ (K.projC χ d a ▷ (toComponent χ).obj W) ≫ K.inComponent χ g =
      (((Real.sqrt d : ℝ) : ℂ) * κ) • 𝟙 _ := by
  have e : K.inComponent χ f ≫ (K.projC χ d a ▷ (toComponent χ).obj W) ≫ K.inComponent χ g =
      (toComponent χ).map ((inclusion (centralImage K.J) K.fib).map f ≫
        (K.openedProjector d a ▷ (W : K.Opened₁)) ≫ (inclusion (centralImage K.J) K.fib).map g) := by
    erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rfl
  rw [e, sandwich_reading K f g κ hr d a, CategoryTheory.Functor.map_smul,
    CategoryTheory.Functor.map_id]
  rfl

/-- **The closures** `tr P̂_a = d` Lemma 17.15, from the closure reading of the code range. -/
theorem openedClosure_of (d : ℕ) (κ : ℂ) (hκ : ((Real.sqrt d : ℝ) : ℂ) * κ = d)
    (hr : codeRange Φ Kin ◁ strandCup Φ ≫ (α_ (codeRange Φ Kin) Φ.strandRange Φ.strandRange).inv ≫
      readerRange Φ Kin ▷ Φ.strandRange ≫ Φ.rangeDagger.adjoint (strandCup Φ) =
        κ • (Φ.rangeDagger.adjoint (unitRange Φ Kin) ▷ 𝟙_ Φ.Ranges ≫ (λ_ (𝟙_ Φ.Ranges)).hom)) :
    K.OpenedClosure χ d := by
  intro a
  rw [inComponent_adjoint, K.sandwichC_reading χ _ _ κ hr d a, hκ]

/-- **The exposed row** `Δ (P̂_a ⊗ 1) Δ† = I/s` (Theorem 17.5), from the exposed reading of the code range. -/
theorem exposedRow_of (copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
      F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))) (d : ℕ) (κ s : ℂ)
    (hκ : ((Real.sqrt d : ℝ) : ℂ) * κ = s)
    (hr : codeRange Φ Kin ◁ strandCopy Φ copy_mem ≫
      (α_ (codeRange Φ Kin) Φ.strandRange Φ.strandRange).inv ≫
      readerRange Φ Kin ▷ Φ.strandRange ≫ Φ.rangeDagger.adjoint (strandCopy Φ copy_mem) =
        κ • (Φ.rangeDagger.adjoint (unitRange Φ Kin) ▷ Φ.strandRange ≫ (λ_ Φ.strandRange).hom))
    (a : K.Point) :
    K.copyC χ copy_mem ≫ (K.projC χ d a ▷ K.strandC χ) ≫
      (K.componentDagger χ).adjoint (K.copyC χ copy_mem) = s • 𝟙 _ := by
  rw [inComponent_adjoint, K.sandwichC_reading χ _ _ κ hr d a, hκ]

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
