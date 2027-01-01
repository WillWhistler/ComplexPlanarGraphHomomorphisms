module

public import SymPlGH.Evaluation.Symmetric.ExtrasWords
public import SymPlGH.Evaluation.Ordinary.ZeroGradeShift

/-!
# The zero-grade words pass the extras on the component with the extras

See Lemma 17.16 (a larger category containing `𝒟` with the central functor from the zero-grade part) and Section 17:
every word of total grade zero passes `T^* vec(Q_g)` literally.

`ZeroGradePasses χ G`: on the component with the extras, for every word `W` of strands and every
extra `g : X → Y`, the total-grade-one block `Π_W` of `W` passes `g` through the crossing of the
code alphabet: `(Π_W ⊗ g) c_(W, Y) = (Π_W ⊗ 1) c_(W, X) (g ⊗ 1)`.

`zeroGradePasses_of_bent` derives it from the categorical form of the neutral passage of a state
(`ZeroGrade`): the crossing
of words is cabled in both variables (`CrossTensor`, `CrossEmpty`, `CrossRight`), and every extra is
a state `σ` of a word `Z` followed by a map `κ` for which the crossing is natural, where the passage
of the strand past `σ` shifts a family of states `τ` with `τ 1 = σ` by the grade of the strand
(the letter case of the neutral passage of a state).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open SymPlGH.Evaluation.Ordinary.ZeroGrade

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

variable (χ : K.ComponentDatum) (G : K.OpenedGrades χ)

/-- The crossing of two strand words read on the component with the extras. -/
abbrev crossQ₂ (W Y : Word Unit) : wQ₂ χ W ⊗ wQ₂ χ Y ⟶ wQ₂ χ Y ⊗ wQ₂ χ W :=
  (eQ₂ χ W Y).inv ≫ genQ₂ χ (Φ.passage.c W Y) (homSpan_le_extend _ _ (Φ.passage.mem W Y)) ≫
    (eQ₂ χ Y W).hom

/-- **hZ** (Lemma 17.16 and Section 17): the total-grade-one block of every
strand word passes every extra, through the passage of the code alphabet. -/
def ZeroGradePasses : Prop :=
  ∀ (W : Word Unit) {X Y : Word Unit} (g : χ.ext.E X Y),
    (eQ₂ χ W X).hom ≫ (totalGrade (eQ₂ χ) (gradeP₂ χ G) W 1 ⊗ₘ genQ₂ χ (χ.ext.t g) (extra_mem g)) ≫
        (eQ₂ χ W Y).inv ≫ genQ₂ χ (Φ.passage.c W Y) (homSpan_le_extend _ _ (Φ.passage.mem W Y)) =
      (eQ₂ χ W X).hom ≫ (totalGrade (eQ₂ χ) (gradeP₂ χ G) W 1 ▷ wQ₂ χ X) ≫ (eQ₂ χ W X).inv ≫
        genQ₂ χ (Φ.passage.c W X) (homSpan_le_extend _ _ (Φ.passage.mem W X)) ≫ (eQ₂ χ X W).hom ≫
        (genQ₂ χ (χ.ext.t g) (extra_mem g) ▷ wQ₂ χ W) ≫ (eQ₂ χ Y W).inv

/-- **A bent presentation of an extra with its letter shift** (Section 17 for one extra): the
extra is a state `σ` of a word `Z` followed by a map `κ: Z X → Y` for which the crossing of every
word is natural, and the passage of the strand past `σ` shifts a family `τ` with `τ 1 = σ` by the
grade of the strand. -/
structure BentShift {X Y : Word Unit} (g : χ.ext.E X Y) where
  Z : Word Unit
  σ : 𝟙_ (Component₂ χ) ⟶ wQ₂ χ Z
  κ : wQ₂ χ (.tensor Z X) ⟶ wQ₂ χ Y
  natural : ∀ W : Word Unit, (wQ₂ χ W ◁ κ) ≫ crossQ₂ χ W Y = crossQ₂ χ W (.tensor Z X) ≫ (κ ▷ wQ₂ χ W)
  bend : genQ₂ χ (χ.ext.t g) (extra_mem g) = stL σ (wQ₂ χ X) ≫ (eQ₂ χ Z X).inv ≫ κ
  τ : G.Γ → (𝟙_ (Component₂ χ) ⟶ wQ₂ χ Z)
  τ_one : τ 1 = σ
  shift : Shifts (crossQ₂ χ) Z τ (.letter ()) (gradeP₂ χ G)

/-- **hZ from the cabled crossing and the bent letter shifts of the extras.** -/
theorem zeroGradePasses_of_bent
    (hT : CrossTensor (eQ₂ χ) (crossQ₂ χ)) (hE : CrossEmpty (e₀Q₂ χ) (crossQ₂ χ))
    (hR : CrossRight (eQ₂ χ) (crossQ₂ χ))
    (bent : ∀ {X Y : Word Unit} (g : χ.ext.E X Y), BentShift χ G g) :
    ZeroGradePasses χ G := by
  intro W X Y g
  obtain ⟨Z, σ, κ, nat, bend, τ, τ_one, shift⟩ := bent g
  have hσ := (shifts_totalGrade (e := eQ₂ χ) (P := gradeP₂ χ G) hT hE shift W).passes
  rw [τ_one] at hσ
  have h := centralPass_unbend (e := eQ₂ χ) hR hσ (nat W) bend
  unfold CentralPass at h
  simp only [crossQ₂, eQ₂, Iso.refl_hom, Iso.refl_inv] at h ⊢
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp,
    Category.id_comp, Category.comp_id]
  erw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id] at h
  exact h

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
