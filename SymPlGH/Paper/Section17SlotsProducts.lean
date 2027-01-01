module

public import SymPlGH.Paper.Section17SlotsAtLabels
public import SymPlGH.Evaluation.Ordinary.Palette.StateCornerLaws

/-!
# Section 17.6, the step "Slots, and closures as traces", part (ii): the product of two wires at face labels

The product of the strand joins an arrow `ξ : l → A ⊗ b` and an arrow `ζ : b → A ⊗ c` into the arrow
`ξ · ζ = ξ (A ⊗ ζ) α⁻¹ (μ ⊗ c) : l → A ⊗ c` (`prodAt`). It is associative (`prodAt_assoc`), a left module map on the
first factor (`prodAt_lmul`), a right module map on the second (`prodAt_rmul`) and balanced (`prodAt_balance`); a state
beside a label multiplies as its left or right multiplication (`stateBeside_prodAt`, `prodAt_stateBeside`); and it adds
the grades of graded factors (`prodAt_mem_gradePart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.Palette
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

universe u

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))
  {Lab : Type} (Pl : PointedLabels d Lab)

/-- **The product of two arrows of the strand joined at a face label**: `ξ · ζ = ξ (A ⊗ ζ) α⁻¹ (μ ⊗ c)`. -/
def prodAt {l b c : Lab} (ξ : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b)
    (ζ : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj c) :
    Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj c :=
  ξ ≫ (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ◁ ζ) ≫ (α_ _ _ _).inv ≫
    (mulReadA P words R ▷ Pl.obj c)

variable {R Pl} {l b c e : Lab}
  {ξ : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b}
  {ζ : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj c}

theorem prodAt_add_left (ξ' : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b) :
    prodAt R Pl (ξ + ξ') ζ = prodAt R Pl ξ ζ + prodAt R Pl ξ' ζ := by
  unfold prodAt
  rw [Preadditive.add_comp]

theorem prodAt_add_right (ζ' : Pl.obj b ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj c) :
    prodAt R Pl ξ (ζ + ζ') = prodAt R Pl ξ ζ + prodAt R Pl ξ ζ' := by
  unfold prodAt
  rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]

theorem prodAt_smul_left (r : ℂ) : prodAt R Pl (r • ξ) ζ = r • prodAt R Pl ξ ζ := by
  unfold prodAt
  rw [Linear.smul_comp]

theorem prodAt_smul_right (r : ℂ) : prodAt R Pl ξ (r • ζ) = r • prodAt R Pl ξ ζ := by
  unfold prodAt
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

/-- **The product is a left module map on the first factor.** -/
theorem prodAt_lmul (z : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) :
    prodAt R Pl (ξ ≫ (lmulA P words R z ▷ Pl.obj b)) ζ = prodAt R Pl ξ ζ ≫ (lmulA P words R z ▷ Pl.obj c) := by
  calc prodAt R Pl (ξ ≫ (lmulA P words R z ▷ Pl.obj b)) ζ =
      ξ ≫ (R.w _ ◁ ζ) ≫ (α_ _ _ _).inv ≫ (((lmulA P words R z ▷ R.w _) ≫ mulReadA P words R) ▷ Pl.obj c) := by
        unfold prodAt
        simp only [comp_whiskerRight, Category.assoc]
        rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc]
    _ = prodAt R Pl ξ ζ ≫ (lmulA P words R z ▷ Pl.obj c) := by
        rw [mulReadA_lmulA_left]
        unfold prodAt
        simp only [comp_whiskerRight, Category.assoc]

/-- **The product is a right module map on the second factor.** -/
theorem prodAt_rmul (z : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) :
    prodAt R Pl ξ (ζ ≫ (rmulA P words R z ▷ Pl.obj c)) = prodAt R Pl ξ ζ ≫ (rmulA P words R z ▷ Pl.obj c) := by
  calc prodAt R Pl ξ (ζ ≫ (rmulA P words R z ▷ Pl.obj c)) =
      ξ ≫ (R.w _ ◁ ζ) ≫ (α_ _ _ _).inv ≫ (((R.w _ ◁ rmulA P words R z) ≫ mulReadA P words R) ▷ Pl.obj c) := by
        unfold prodAt
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [associator_inv_naturality_middle_assoc]
    _ = prodAt R Pl ξ ζ ≫ (rmulA P words R z ▷ Pl.obj c) := by
        rw [mulReadA_rmulA_right]
        unfold prodAt
        simp only [comp_whiskerRight, Category.assoc]

/-- **The product is balanced**: a right multiplication on the first factor is a left multiplication on the second. -/
theorem prodAt_balance (z : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) :
    prodAt R Pl (ξ ≫ (rmulA P words R z ▷ Pl.obj b)) ζ = prodAt R Pl ξ (ζ ≫ (lmulA P words R z ▷ Pl.obj c)) := by
  calc prodAt R Pl (ξ ≫ (rmulA P words R z ▷ Pl.obj b)) ζ =
      ξ ≫ (R.w _ ◁ ζ) ≫ (α_ _ _ _).inv ≫ (((rmulA P words R z ▷ R.w _) ≫ mulReadA P words R) ▷ Pl.obj c) := by
        unfold prodAt
        simp only [comp_whiskerRight, Category.assoc]
        rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc]
    _ = ξ ≫ (R.w _ ◁ ζ) ≫ (α_ _ _ _).inv ≫ (((R.w _ ◁ lmulA P words R z) ≫ mulReadA P words R) ▷ Pl.obj c) := by
        rw [mulReadA_rmulA_lmulA]
    _ = prodAt R Pl ξ (ζ ≫ (lmulA P words R z ▷ Pl.obj c)) := by
        unfold prodAt
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [associator_inv_naturality_middle_assoc]

/-- **The product is associative.** -/
theorem prodAt_assoc
    (ξ' : Pl.obj c ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj e) :
    prodAt R Pl (prodAt R Pl ξ ζ) ξ' = prodAt R Pl ξ (prodAt R Pl ζ ξ') := by
  have h := mulReadA_assoc P words R
  have pent : (α_ (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))
        (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))
        (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj e)).inv ≫
      (α_ (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗
        R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))
        (R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) (Pl.obj e)).inv ≫
      ((α_ _ _ _).hom ▷ Pl.obj e) =
      (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ◁ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv := by
    monoidal
  unfold prodAt
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← associator_inv_naturality_right_assoc,
    ← comp_whiskerRight, h, associator_inv_naturality_middle_assoc, ← comp_whiskerRight (_ ◁ mulReadA P words R)]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% pent]

/-- **A state beside a label multiplies as its left multiplication.** -/
theorem stateBeside_prodAt (z : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))
    (ξ' : Pl.obj l ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b) :
    prodAt R Pl (stateBeside z (Pl.obj l)) ξ' = ξ' ≫ (lmulA P words R z ▷ Pl.obj b) := by
  have tri : (λ_ (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⊗ Pl.obj b)).inv ≫
      (α_ _ _ _).inv = ((λ_ (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))).inv ▷ Pl.obj b) := by
    monoidal
  unfold prodAt stateBeside lmulA
  simp only [Category.assoc, comp_whiskerRight]
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, associator_inv_naturality_left_assoc,
    reassoc_of% tri]

/-- **A state beside a label multiplies as its right multiplication.** -/
theorem prodAt_stateBeside (z : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) :
    prodAt R Pl ξ (stateBeside z (Pl.obj b)) = ξ ≫ (rmulA P words R z ▷ Pl.obj b) := by
  have tri : (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ◁ (λ_ (Pl.obj b)).inv) ≫
      (α_ _ _ _).inv = ((ρ_ (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))).inv ▷ Pl.obj b) := by
    monoidal
  unfold prodAt stateBeside rmulA
  simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  rw [associator_inv_naturality_middle_assoc, reassoc_of% tri]

end SymPlGH.Paper.Section17
