module

public import SymPlGH.Evaluation.Symmetric.ZeroGradeCabling
public import SymPlGH.Evaluation.Symmetric.PaletteInclusion
public import SymPlGH.Evaluation.Structural.ZeroGradeCodeData
public import SymPlGH.Evaluation.Ordinary.ZeroGradeBridge
public import SymPlGH.Evaluation.Symmetric.ExtrasPassage

/-!
# The strand data of the letter shift on the component with the extras

See Section 17 and Lemma 17.16.
The reading `toExtComponent χ` of a unit component in the component with the extras is additive,
linear (`toExtComponent_map_add`, `toExtComponent_map_smul`, `toExtComponent_map_sum`) and carries
the tensor product of arrows (`toExtComponent_map_tensorHom`). Through
it, the code `K` with its product, coproduct, counit and opened points, the reader of the strand,
the product `m = COPY†` and unit `η` of the strand, and the grade projectors `P̂_a` of the opened
grades satisfy every input of `ZeroGrade.letter_shift_of_reader` that concerns the strand alone:
the Frobenius and counit laws and the copied points (Section 17), the action of the code (Lemma 17.6),
the orthogonal resolution by the grade projectors and the fusion of grades (from the natural grade
projectors), the unit and associativity of `m`, the states `e_g` of Theorem 17.5 (from the coisometries of the
grades), `P̂_a η = [a = 1] η`, and a costate of `η`. The crossing of the strand is the reading of the
braiding, so it is natural for `m` (`strand_copyNat`) and flips `η` past every state
(`strand_unitFlip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open SymPlGH.Evaluation.Ordinary.ZeroGrade
open OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal
attribute [local instance] to_extended_additive to_extended_linear
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

variable (χ : K.ComponentDatum)

section Transport

/-- The functor to the extended component preserves zero. -/
theorem toExtComponent_map_zero (X Y : K.Component χ) :
    (toExtComponent χ).map (0 : X ⟶ Y) = 0 := by
  have h := toExtComponent_map_smul χ (0 : ℂ) (0 : X ⟶ Y)
  rwa [zero_smul, zero_smul] at h

/-- The functor to the extended component preserves finite sums. -/
theorem toExtComponent_map_sum {X Y : K.Component χ} {ι : Type} (s : Finset ι)
    (f : ι → (X ⟶ Y)) :
    (toExtComponent χ).map (∑ i ∈ s, f i) = ∑ i ∈ s, (toExtComponent χ).map (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact toExtComponent_map_zero χ X Y
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toExtComponent_map_add, ih]

/-- The functor to the extended component preserves tensor products. -/
alias toExtComponent_map_tensorHom := SymPlGH.Evaluation.Symmetric.CodeOpeningData.toExtComponent_tensorHom

end Transport

/-- The strand unit followed by its adjoint is `dim` times the identity of the unit. -/
theorem strandUnit_norm (unit_mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈
      F₁.homSpan .empty (.letter ())) :
    strandUnit Φ unit_mem ≫ Φ.rangeDagger.adjoint (strandUnit Φ unit_mem) =
      (F₁.dim () : ℂ) • 𝟙 (𝟙_ Φ.Ranges) := by
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_comp, TypedFamily.rread_adjoint, TypedFamily.rread_smul,
    TypedFamily.rread_id]
  change (Matrix.of fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ))ᴴ *
    (Matrix.of fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) = (F₁.dim () : ℂ) • (1 : Matrix Unit Unit ℂ)
  ext u v
  simp [Matrix.mul_apply]

section Grades

variable (G : K.OpenedGrades χ)

/-- The grade projector `P̂_a` of the strand on the unit component. -/
abbrev gradeC (a : G.Γ) : K.strandC χ ⟶ K.strandC χ :=
  (G.grades.projection a).app (K.strandC χ)

/-- The product `m = COPY†` of the strand on the unit component. -/
abbrev prodC : K.strandC χ ⊗ K.strandC χ ⟶ K.strandC χ :=
  (K.componentDagger χ).adjoint (K.copyC χ G.copy_mem)

/-- The unit `η` of the strand on the unit component. -/
abbrev unitC : 𝟙_ (K.Component χ) ⟶ K.strandC χ := K.inComponent χ (strandUnit Φ G.unit_mem)

/-- The grade projectors are orthogonal idempotents. -/
theorem gradeC_mul (a b : G.Γ) :
    gradeC χ G a ≫ gradeC χ G b = if a = b then gradeC χ G a else 0 := by
  split_ifs with h
  · subst h; exact G.grades.idempotent _ a
  · exact G.grades.orthogonal _ h

/-- The grade projectors sum to the identity. -/
theorem gradeC_sum : ∑ a, gradeC χ G a = 𝟙 _ := G.grades.total _

/-- **The fusion of grades** (Lemma 17.15): the product of the grade-`a` and grade-`b` parts lies
in grade `a b`, since the grade projectors are natural and multiplicative on tensor products. -/
theorem gradeC_fusion (a b d : G.Γ) :
    (gradeC χ G a ⊗ₘ gradeC χ G b) ≫ prodC χ G ≫ gradeC χ G d =
      if d = a * b then (gradeC χ G a ⊗ₘ gradeC χ G b) ≫ prodC χ G else 0 := by
  have nat := (G.grades.projection d).naturality (prodC χ G)
  simp only [Functor.id_map] at nat
  have pp : (G.grades.projection (a * b)).app (K.strandC χ ⊗ K.strandC χ) ≫
      (G.grades.projection d).app (K.strandC χ ⊗ K.strandC χ) =
      if d = a * b then (G.grades.projection (a * b)).app (K.strandC χ ⊗ K.strandC χ) else 0 := by
    split_ifs with h
    · subst h; exact G.grades.idempotent _ _
    · exact G.grades.orthogonal _ (Ne.symm h)
  have key : (gradeC χ G a ⊗ₘ gradeC χ G b) ≫
      (G.grades.projection d).app (K.strandC χ ⊗ K.strandC χ) =
      if d = a * b then gradeC χ G a ⊗ₘ gradeC χ G b else 0 := by
    conv_lhs => rw [← G.grades.tensor _ _ a b]
    rw [Category.assoc, pp]
    split_ifs
    · exact G.grades.tensor _ _ a b
    · exact Limits.comp_zero
  rw [nat, ← Category.assoc, key]
  split_ifs
  · rfl
  · exact Limits.zero_comp

/-- The unit has grade `1`. -/
theorem unitC_gradeC (a : G.Γ) :
    unitC χ G ≫ gradeC χ G a = if a = 1 then unitC χ G else 0 := by
  have h1 : unitC χ G ≫ gradeC χ G 1 = unitC χ G := G.unit_grade
  split_ifs with h
  · subst h; exact h1
  · rw [← h1, Category.assoc, G.grades.orthogonal _ (Ne.symm h), Limits.comp_zero]

/-- The state `e_g = |Γ| η (P̂_g ⊗ P̂_(g⁻¹) m)† ` of 5.1, with first factor in grade `g`. -/
def egC (g : G.Γ) : 𝟙_ (K.Component χ) ⟶ K.strandC χ ⊗ K.strandC χ :=
  (Fintype.card G.Γ : ℂ) • (unitC χ G ≫ (K.componentDagger χ).adjoint
    ((gradeC χ G g ⊗ₘ gradeC χ G g⁻¹) ≫ prodC χ G) ≫ (gradeC χ G g ⊗ₘ gradeC χ G g⁻¹))

/-- The grade points have their grade. -/
theorem egC_grade (g : G.Γ) : egC χ G g ≫ (gradeC χ G g ▷ K.strandC χ) = egC χ G g := by
  unfold egC
  rw [Linear.smul_comp]
  congr 1
  simp only [Category.assoc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, G.grades.idempotent]

/-- The product of a grade point is the unit. -/
theorem egC_prod (g : G.Γ) : egC χ G g ≫ prodC χ G = unitC χ G := by
  unfold egC
  have h := G.coisometry g g⁻¹
  rw [mul_inv_cancel] at h
  rw [Linear.smul_comp]
  simp only [Category.assoc]
  rw [← Linear.comp_smul]
  erw [h]
  exact G.unit_grade

include G in
/-- The strand has nonzero dimension: otherwise `η` vanishes, so does the identity of the strand
by the unit law of `m`, and with it every grade projector. -/
theorem dim_ne_zero : (F₁.dim () : ℂ) ≠ 0 := by
  intro h0
  have h1 : unitC χ G ≫ (K.componentDagger χ).adjoint (unitC χ G) = 0 := by
    rw [inComponent_adjoint, ← inComponent_map_comp, strandUnit_norm, h0, K.inComponent_smul χ,
      zero_smul]
  have h2 := K.eq_zero_of_comp_adjoint χ _ h1
  have h3 := K.product_unit_c χ G.copy_mem G.unit_mem
  change (ρ_ (K.strandC χ)).inv ≫ (K.strandC χ ◁ unitC χ G) ≫ prodC χ G = 𝟙 _ at h3
  rw [h2, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero] at h3
  apply G.P_ne_zero 1
  change gradeC χ G 1 = 0
  rw [← Category.comp_id (gradeC χ G 1), ← h3, Limits.comp_zero]

/-- A costate of `η`: `η ε = 1` for `ε = n⁻¹ η†`. -/
theorem unitC_costate :
    unitC χ G ≫ ((F₁.dim () : ℂ)⁻¹ • (K.componentDagger χ).adjoint (unitC χ G)) = 𝟙 _ := by
  rw [Linear.comp_smul, inComponent_adjoint, ← inComponent_map_comp, strandUnit_norm,
    K.inComponent_smul χ, smul_smul, inv_mul_cancel₀ (dim_ne_zero χ G), one_smul]
  exact (toComponent χ).map_id _

end Grades

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
