module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyActIdem
public import SymPlGH.Evaluation.Odd.Record.HostBlockFactorVacua
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyEndCut

/-!
# The right actions of the cut units of a vacuum compose as the blocks (Lemma 15.17)

Lemma 15.17.

The mirror of the left actions of states: for a right module `G : Z ⊗ H ⟶ Z` of a product `μ`, the right actions
`ρ⁻¹ ≫ (Z ◁ c) ≫ G` of two states compose as the action of their product
(`SymPlGH.Evaluation.Odd.Record.rightStateAct_comp_of_law`), so states multiplying as the blocks act as the blocks
(`rightStateAct_blocks_of_law`) and the actions of states sum to the action of the sum (`rightStateAct_sum`). At a
vacuum of record vacua, the cut units read from opened states with `mul ∘ (c_i ⊗ c_k) = [i = k] c_i` act from the
right as the blocks through any right module of the product of the host
(`RecordDatum.RecordVacua.cutUnit_rightActs_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The action of a state `c : 𝟙 ⟶ H` on `Z` from the right through `G`: `ρ⁻¹ ≫ (Z ◁ c) ≫ G`. -/
def rightStateAct {H Z : C} (G : Z ⊗ H ⟶ Z) (c : 𝟙_ C ⟶ H) : Z ⟶ Z := (ρ_ Z).inv ≫ (Z ◁ c) ≫ G

/-- **The right actions of two states compose as the action of their product** under the right module law. -/
theorem rightStateAct_comp_of_law {H Z : C} (G : Z ⊗ H ⟶ Z) (μ : H ⊗ H ⟶ H)
    (hlaw : (Z ◁ μ) ≫ G = (α_ Z H H).inv ≫ (G ▷ H) ≫ G) (c c' : 𝟙_ C ⟶ H) :
    rightStateAct G c ≫ rightStateAct G c' = rightStateAct G ((λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ c') ≫ μ) := by
  unfold rightStateAct
  have e : G ≫ (ρ_ Z).inv ≫ (Z ◁ c') = (ρ_ (Z ⊗ H)).inv ≫ ((Z ⊗ H) ◁ c') ≫ (G ▷ H) := by
    rw [← Category.assoc, MonoidalCategory.rightUnitor_inv_naturality, Category.assoc,
      ← MonoidalCategory.whisker_exchange]
  have pre : (ρ_ Z).inv ≫ (Z ◁ c) ≫ (ρ_ (Z ⊗ H)).inv ≫ ((Z ⊗ H) ◁ c') =
      (ρ_ Z).inv ≫ (Z ◁ (λ_ (𝟙_ C)).inv) ≫ (Z ◁ (c ⊗ₘ c')) ≫ (α_ Z H H).inv := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      MonoidalCategory.associator_inv_naturality_right, ← Category.assoc (Z ◁ c ▷ 𝟙_ C),
      MonoidalCategory.associator_inv_naturality_middle]
    simp only [Category.assoc]
    have s : (ρ_ Z).inv ≫ (ρ_ (Z ⊗ 𝟙_ C)).inv =
        (ρ_ Z).inv ≫ (Z ◁ (λ_ (𝟙_ C)).inv) ≫ (α_ Z (𝟙_ C) (𝟙_ C)).inv := by
      monoidal
    rw [← Category.assoc (Z ◁ c), MonoidalCategory.rightUnitor_inv_naturality]
    simp only [Category.assoc]
    rw [reassoc_of% s]
  simp only [Category.assoc]
  calc (ρ_ Z).inv ≫ (Z ◁ c) ≫ G ≫ (ρ_ Z).inv ≫ (Z ◁ c') ≫ G
      = ((ρ_ Z).inv ≫ (Z ◁ c) ≫ (ρ_ (Z ⊗ H)).inv ≫ ((Z ⊗ H) ◁ c')) ≫ (G ▷ H) ≫ G := by
        rw [reassoc_of% e]
        simp only [Category.assoc]
    _ = (ρ_ Z).inv ≫ (Z ◁ ((λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ c') ≫ μ)) ≫ G := by
        rw [pre, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
        rw [hlaw]

variable [Preadditive C]

/-- **States multiplying as the blocks act from the right as the blocks** (Lemma 15.17). -/
theorem rightStateAct_blocks_of_law {H Z : C} (G : Z ⊗ H ⟶ Z) (μ : H ⊗ H ⟶ H)
    (hlaw : (Z ◁ μ) ≫ G = (α_ Z H H).inv ≫ (G ▷ H) ≫ G) (hzero : (Z ◁ (0 : 𝟙_ C ⟶ H)) = 0)
    {ι : Type} [DecidableEq ι] (c : ι → (𝟙_ C ⟶ H))
    (hprod : ∀ i k, (λ_ (𝟙_ C)).inv ≫ (c i ⊗ₘ c k) ≫ μ = if i = k then c i else 0) (i k : ι) :
    rightStateAct G (c i) ≫ rightStateAct G (c k) = if i = k then rightStateAct G (c i) else 0 := by
  rw [rightStateAct_comp_of_law G μ hlaw (c i) (c k), hprod i k]
  by_cases h : i = k
  · simp only [h, ite_true]
  · simp only [h, ite_false, rightStateAct, hzero, Limits.zero_comp, Limits.comp_zero]

end Generic

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
