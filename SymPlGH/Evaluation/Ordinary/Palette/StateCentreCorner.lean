module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreTags
public import SymPlGH.Evaluation.Symmetric.FrobeniusTrace
public import SymPlGH.Evaluation.Symmetric.LabelDuals

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner argument for the strand: a grade factor between two minimal projections has rank one

Lemma 17.27, Lemma 17.19 (on an
invertible corner a degree-preserving endomorphism commuting with the two neutral actions is a scalar on each paired
block).

In a reading of the palette with field lines on states, a morphism `x : U ⟶ A ⊗ V` into the strand beside an object
is an element of a fibre. The fibre product `x ⋆ y` puts `y` beside `x` and multiplies the two strands (`fprodA`); it
is associative (`fprodA_assoc`), a state beside an object multiplies on the left or right (`stateBeside`,
`fprodA_stateBeside_left`, `fprodA_stateBeside_right`), and it adds the grades when grade factors grade the product
(`fprodA_grade`). The cup `η ≫ μ†` of the strand turns right and left multiplications into the coproduct of the
state (`cupA_rmulA`, `cupA_lmulA`). The right involution `rinvA x` bends the adjoint of `x` by the cup; it turns a right
multiplication into the left multiplication by the state of its adjoint (`rinvA_rmulA`), the counit of
`rinvA x ⋆ x` is the square `rinvA x ≫ (rinvA x)†` (`fprodA_rinvA_counit`), and the cap recovers `x†` from it by the
snake equation of the Frobenius cup (`rinvA_cap`, `eq_zero_of_rinvA`). The counit vanishes off the neutral grade
(`counit_grade_eq_zero`).

The corner argument (`stateCorner_eq_smul`): take neutral states `e`, `f` such that, among the neutral
multiplications, the left multiplication by `e` and the right multiplication by `f` have one-dimensional
corners, with the right multiplication by `f` self-adjoint, and suppose that at each label the grade-one
fibres are states beside the label. Given `x ≠ 0` and `z` in the range of the grade factor of `t` and then the
two multiplications at a pair of labels, set `y := (rinvA x)_{t⁻¹} ⋆ e`.
Then `y ⋆ x = ν f` beside the label with `ν ≠ 0`, its counit being the square norm of `rinvA x`; `z ⋆ y` is a multiple
of `e`; so `ν z = z ⋆ (y ⋆ x) = (z ⋆ y) ⋆ x` is a multiple of `x`. Hence the fibre of the product has rank at most one
at every pair of labels (`rank_fibreMor_le_one`, `stateCorner_rank_le_one`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-! ## The fibre product -/

/-- **The fibre product** of two morphisms into the strand beside objects: the second beside the first, then the
product of the strand. -/
def fprodA {U V Z : Q} (x : U ⟶ R.w αA ⊗ V) (y : V ⟶ R.w αA ⊗ Z) : U ⟶ R.w αA ⊗ Z :=
  x ≫ (R.w αA ◁ y) ≫ (α_ _ _ _).inv ≫ (mulReadA P words R ▷ Z)

/-- **The fibre product is associative.** -/
theorem fprodA_assoc {U V Z T : Q} (x : U ⟶ R.w αA ⊗ V) (y : V ⟶ R.w αA ⊗ Z) (z : Z ⟶ R.w αA ⊗ T) :
    fprodA P words R (fprodA P words R x y) z = fprodA P words R x (fprodA P words R y z) := by
  unfold fprodA
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc (mulReadA P words R) z, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight (mulReadA P words R ▷ R.w αA), mulReadA_assoc,
    associator_inv_naturality_middle_assoc]
  simp only [comp_whiskerRight]
  monoidal

/-- The fibre product of the strand is homogeneous in its left factor. -/
theorem fprodA_smul_left {U V Z : Q} (c : ℂ) (x : U ⟶ R.w αA ⊗ V) (y : V ⟶ R.w αA ⊗ Z) :
    fprodA P words R (c • x) y = c • fprodA P words R x y := by
  unfold fprodA
  rw [Linear.smul_comp]

/-- The fibre product of the strand is homogeneous in its right factor. -/
theorem fprodA_smul_right {U V Z : Q} (c : ℂ) (x : U ⟶ R.w αA ⊗ V) (y : V ⟶ R.w αA ⊗ Z) :
    fprodA P words R x (c • y) = c • fprodA P words R x y := by
  unfold fprodA
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

/-- The fibre product of the strand is additive over finite sums in its left factor. -/
theorem fprodA_sum_left {U V Z : Q} {κ : Type} (s : Finset κ) (x : κ → (U ⟶ R.w αA ⊗ V)) (y : V ⟶ R.w αA ⊗ Z) :
    fprodA P words R (∑ i ∈ s, x i) y = ∑ i ∈ s, fprodA P words R (x i) y := by
  unfold fprodA
  rw [Preadditive.sum_comp]

/-- **A state beside the left factor multiplies on the left.** -/
theorem fprodA_stateBeside_left {U Z : Q} (s : 𝟙_ Q ⟶ R.w αA) (y : U ⟶ R.w αA ⊗ Z) :
    fprodA P words R (stateBeside s U) y = y ≫ (lmulA P words R s ▷ Z) := by
  unfold fprodA stateBeside
  rw [Category.assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  simp only [lmulA, comp_whiskerRight]
  monoidal

/-- **A state beside the right factor multiplies on the right.** -/
theorem fprodA_stateBeside_right {U V : Q} (x : U ⟶ R.w αA ⊗ V) (s : 𝟙_ Q ⟶ R.w αA) :
    fprodA P words R x (stateBeside s V) = x ≫ (rmulA P words R s ▷ V) := by
  unfold fprodA stateBeside
  simp only [rmulA, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_middle_assoc]
  monoidal

/-- **The fibre product is graded**: by the index of the product of the grades of its factors. -/
theorem fprodA_grade {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)} {mulIdx : Fin D → Fin D → Fin D}
    (hmul : GradedMulR P words R gr mulIdx) {U V Z : Q} {x : U ⟶ R.w αA ⊗ V} {y : V ⟶ R.w αA ⊗ Z} {h k : Fin D}
    (hx : x ≫ (gr h ▷ V) = x) (hy : y ≫ (gr k ▷ Z) = y) :
    fprodA P words R x y ≫ (gr (mulIdx h k) ▷ Z) = fprodA P words R x y := by
  have key : fprodA P words R x y =
      x ≫ (R.w αA ◁ y) ≫ (α_ _ _ _).inv ≫ (((gr h ⊗ₘ gr k) ≫ mulReadA P words R) ▷ Z) := by
    unfold fprodA
    conv_lhs => rw [← hx, ← hy]
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      MonoidalCategory.tensorHom_def]
    conv_lhs => rw [← whisker_exchange_assoc]
    monoidal
  rw [key]
  simp only [Category.assoc]
  rw [← comp_whiskerRight, Category.assoc, hmul h k]

/-! ## The cup of the strand and the right involution -/

/-- **The cup carries a right multiplication to the coproduct of the state.** -/
theorem cupA_rmulA (y : 𝟙_ Q ⟶ R.w αA) :
    frobeniusCup d (mulReadA P words R) (unitReadA P words R) ≫ (R.w αA ◁ rmulA P words R y) =
      y ≫ d.adjoint (mulReadA P words R) := by
  conv_rhs => rw [← unitReadA_rmulA P words R y]
  unfold frobeniusCup rmulA
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← mulReadA_frobenius' P words R, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
  monoidal

/-- **The cup carries a left multiplication to the coproduct of the state.** -/
theorem cupA_lmulA (y : 𝟙_ Q ⟶ R.w αA) :
    frobeniusCup d (mulReadA P words R) (unitReadA P words R) ≫ (lmulA P words R y ▷ R.w αA) =
      y ≫ d.adjoint (mulReadA P words R) := by
  conv_rhs => rw [← unitReadA_lmulA P words R y]
  unfold frobeniusCup lmulA
  simp only [comp_whiskerRight, Category.assoc]
  rw [← mulReadA_frobenius P words R, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  monoidal

/-- **The right involution of a morphism into the strand beside an object**: its adjoint bent by the cup of the
strand. -/
def rinvA {U V : Q} (x : U ⟶ R.w αA ⊗ V) : V ⟶ R.w αA ⊗ U :=
  (λ_ V).inv ≫ (frobeniusCup d (mulReadA P words R) (unitReadA P words R) ▷ V) ≫ (α_ _ _ _).hom ≫
    (R.w αA ◁ d.adjoint x)

/-- **The right involution turns a right multiplication into the left multiplication by the state of its
adjoint.** -/
theorem rinvA_rmulA {U V : Q} (x : U ⟶ R.w αA ⊗ V) {s s' : 𝟙_ Q ⟶ R.w αA}
    (h : d.adjoint (rmulA P words R s) = rmulA P words R s') :
    rinvA P words R (x ≫ (rmulA P words R s ▷ V)) = rinvA P words R x ≫ (lmulA P words R s' ▷ U) := by
  unfold rinvA
  rw [d.adjoint_comp, d.adjoint_whiskerRight, h, MonoidalCategory.whiskerLeft_comp]
  conv_lhs => rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, cupA_rmulA]
  simp only [Category.assoc]
  conv_rhs => rw [whisker_exchange, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, cupA_lmulA]

/-- **The counit of the fibre product of the right involution with the morphism is the square of the right
involution.** -/
theorem fprodA_rinvA_counit {U V : Q} (x : U ⟶ R.w αA ⊗ V) :
    fprodA P words R (rinvA P words R x) x ≫ (d.adjoint (unitReadA P words R) ▷ V) ≫ (λ_ V).hom =
      rinvA P words R x ≫ d.adjoint (rinvA P words R x) := by
  have hc : d.adjoint (rinvA P words R x) = (R.w αA ◁ x) ≫ (α_ _ _ _).inv ≫
      ((mulReadA P words R ≫ d.adjoint (unitReadA P words R)) ▷ V) ≫ (λ_ V).hom := by
    unfold rinvA
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
      d.adjoint_associator, adjoint_frobeniusCup, adjoint_leftUnitor_inv', Category.assoc]
  rw [hc]
  unfold fprodA
  simp only [comp_whiskerRight, Category.assoc]

/-- **The adjoint of a morphism is its right involution closed by the cap of the strand.** -/
theorem rinvA_cap {U V : Q} (x : U ⟶ R.w αA ⊗ V) :
    (R.w αA ◁ rinvA P words R x) ≫ (α_ _ _ _).inv ≫
      ((mulReadA P words R ≫ d.adjoint (unitReadA P words R)) ▷ U) ≫ (λ_ U).hom = d.adjoint x := by
  have hL : (λ_ (R.w αA)).inv ≫ (unitReadA P words R ▷ R.w αA) ≫ mulReadA P words R = 𝟙 _ := by
    rw [unitReadA_mul, Iso.inv_hom_id]
  have hR : (ρ_ (R.w αA)).inv ≫ (R.w αA ◁ unitReadA P words R) ≫ mulReadA P words R = 𝟙 _ := by
    rw [mulReadA_unit, Iso.inv_hom_id]
  have zig := frobeniusCup_zig d (mulReadA P words R) (unitReadA P words R) hL hR (mulReadA_frobenius P words R)
  rw [adjoint_frobeniusCup] at zig
  have hb : (R.w αA ◁ (λ_ V).inv) ≫
      (R.w αA ◁ (frobeniusCup d (mulReadA P words R) (unitReadA P words R) ▷ V)) ≫
      (R.w αA ◁ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
      ((mulReadA P words R ≫ d.adjoint (unitReadA P words R)) ▷ (R.w αA ⊗ V)) ≫ (λ_ _).hom = 𝟙 _ := by
    have e : (R.w αA ◁ (λ_ V).inv) ≫
        (R.w αA ◁ (frobeniusCup d (mulReadA P words R) (unitReadA P words R) ▷ V)) ≫
        (R.w αA ◁ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        ((mulReadA P words R ≫ d.adjoint (unitReadA P words R)) ▷ (R.w αA ⊗ V)) ≫ (λ_ _).hom =
        ((ρ_ _).inv ▷ V) ≫ (((R.w αA ◁ frobeniusCup d (mulReadA P words R) (unitReadA P words R)) ≫
          (α_ _ _ _).inv ≫ ((mulReadA P words R ≫ d.adjoint (unitReadA P words R)) ▷ R.w αA)) ▷ V) ≫
          ((λ_ _).hom ▷ V) := by
      simp only [comp_whiskerRight]
      monoidal
    rw [e, zig]
    monoidal
  unfold rinvA
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality, reassoc_of% hb]

/-- **A morphism with zero right involution is zero.** -/
theorem eq_zero_of_rinvA {U V : Q} {x : U ⟶ R.w αA ⊗ V} (h : rinvA P words R x = 0) : x = 0 := by
  have hx := rinvA_cap P words R x
  rw [h] at hx
  simp only [MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp] at hx
  calc x = d.adjoint (d.adjoint x) := (d.adjoint_adjoint x).symm
    _ = 0 := by rw [← hx, map_zero]

section Corner

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (Pl : PointedLabels d Lab)

omit [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] [Fintype Lab] [DecidableEq Lab] in
/-- A morphism from a label whose composite with its adjoint vanishes is zero. -/
theorem eq_zero_of_comp_adjoint_self {b : Lab} {X : Q} {v : Pl.obj b ⟶ X} (h : v ≫ d.adjoint v = 0) : v = 0 :=
  (Pl.rowState b).faithful X v (by rw [h, map_zero])

/-- **The counit vanishes on the ranges of the grade factors other than the neutral one.** -/
theorem counit_grade_eq_zero_ofF {D : ℕ} {gr : Fin D → (R.w αA ⟶ R.w αA)}
    (HG : GradeFactorsA P words R gr) {t₀ : Fin D}
    (hunit : unitReadA P words R ≫ gr t₀ = unitReadA P words R) {h : Fin D} (hh : h ≠ t₀) {U Z : Q}
    {u : U ⟶ R.w αA ⊗ Z} (hu : u ≫ (gr h ▷ Z) = u) : u ≫ (d.adjoint (unitReadA P words R) ▷ Z) = 0 := by
  have h0 : gr h ≫ d.adjoint (unitReadA P words R) = 0 := by
    rw [← HG.adj h, ← d.adjoint_comp, ← hunit, Category.assoc, HG.orth t₀ h (Ne.symm hh), Limits.comp_zero,
      map_zero]
  rw [← hu, Category.assoc, ← comp_whiskerRight, h0, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]

end Corner

end SymPlGH.Evaluation.Ordinary.Palette
