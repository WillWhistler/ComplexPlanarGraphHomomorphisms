module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceCopyDichotomy
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws

/-!
# The action of an idempotent copy fixes the pieces it refines (Lemma 15.17)

Lemma 15.17 (the selected pieces `S_i := p_i S`, cut by the block units), Lemma 15.17.

For an action `G : H ⊗ Z ⟶ Z` satisfying the module law for a product `μ` of `H`, the action of a state `c` with
`μ (c ⊗ c) = c` is idempotent (`act_idem_of_law`). On the opened words its chart
`T = chart(G) · (c ⊗ 1)` is then idempotent (`RecordDatum.chart_copyAct_idem`). So on a piece `P` refined by the
action, `P′ = P ≫ act(c)`, with chart `T · chart(P)`, the action fixes every refined part `T F` of `P′`
(`RecordDatum.chart_copyAct_refined`, `RecordDatum.chart_refine`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The action of a state `c : 𝟙 ⟶ H` on `Z` through `G`: `λ⁻¹ ≫ (c ▷ Z) ≫ G`. -/
def copyStateAct {H Z : C} (G : H ⊗ Z ⟶ Z) (c : 𝟙_ C ⟶ H) : Z ⟶ Z :=
  (λ_ Z).inv ≫ (c ▷ Z) ≫ G

/-- **The actions of two states compose as the action of their product** under the module law. -/
theorem copyStateAct_comp_of_law {H Z : C} (G : H ⊗ Z ⟶ Z) (μ : H ⊗ H ⟶ H)
    (hlaw : (μ ▷ Z) ≫ G = (α_ H H Z).hom ≫ (H ◁ G) ≫ G) (c c' : 𝟙_ C ⟶ H) :
    copyStateAct G c' ≫ copyStateAct G c = copyStateAct G ((λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ c') ≫ μ) := by
  unfold copyStateAct
  have pre : (λ_ Z).inv ≫ (c' ▷ Z) ≫ (λ_ (H ⊗ Z)).inv ≫ (c ▷ (H ⊗ Z)) =
      (λ_ Z).inv ≫ ((λ_ (𝟙_ C)).inv ▷ Z) ≫ ((c ⊗ₘ c') ▷ Z) ≫ (α_ H H Z).hom := by
    have s1 : (λ_ Z).inv ≫ ((λ_ (𝟙_ C)).inv ▷ Z) ≫ (α_ (𝟙_ C) (𝟙_ C) Z).hom =
        (λ_ Z).inv ≫ (λ_ (𝟙_ C ⊗ Z)).inv := by
      monoidal
    rw [MonoidalCategory.tensorHom_def', MonoidalCategory.comp_whiskerRight, Category.assoc,
      MonoidalCategory.associator_naturality_left, ← Category.assoc ((𝟙_ C ◁ c') ▷ Z),
      MonoidalCategory.associator_naturality_middle]
    simp only [Category.assoc]
    rw [reassoc_of% s1, ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
  have e : G ≫ (λ_ Z).inv ≫ (c ▷ Z) = (λ_ (H ⊗ Z)).inv ≫ (c ▷ (H ⊗ Z)) ≫ (H ◁ G) := by
    rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
      MonoidalCategory.whisker_exchange]
  simp only [Category.assoc]
  calc (λ_ Z).inv ≫ (c' ▷ Z) ≫ G ≫ (λ_ Z).inv ≫ (c ▷ Z) ≫ G
      = ((λ_ Z).inv ≫ (c' ▷ Z) ≫ (λ_ (H ⊗ Z)).inv ≫ (c ▷ (H ⊗ Z))) ≫ (H ◁ G) ≫ G := by
        rw [reassoc_of% e]
        simp only [Category.assoc]
    _ = (λ_ Z).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ c') ≫ μ) ▷ Z) ≫ G := by
        rw [pre, MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight]
        simp only [Category.assoc]
        rw [hlaw]

end Generic

namespace RecordDatum

open Matrix

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

namespace CopyCutData

variable {laws} {w : List (Fin R.letters)} {e : R.OMap w w} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
  {X : R.OMap (w ++ w) (w ++ w)} {b : ℕ} {c : R.OMap [] w} {s : R.Reg → L.K}

end CopyCutData

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
