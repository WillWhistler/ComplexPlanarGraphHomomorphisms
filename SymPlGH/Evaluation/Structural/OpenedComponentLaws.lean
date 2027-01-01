module

public import SymPlGH.Evaluation.Structural.OpenedStatements
public import SymPlGH.Evaluation.Structural.OpenedProducts

/-!
# The opened projectors on the component

Theorem 13.16: the orthogonality and the resolution of the opened
projectors pass to every component of the opened category, since the quotient functor is additive.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames

section Generic

variable {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {ι : Type*} [Fintype ι] [Group ι] {X : C} (P : ι → (X ⟶ X)) (Δ : X ⟶ X ⊗ X)

/-- A COPY whose fusion table is the group law preserves the total grade:
`P_a Δ = Δ Σ_b P_b ⊗ P_(b⁻¹ a)`. -/
theorem copy_grade_of_off (resolution : ∑ i, P i = 𝟙 X)
    (off : ∀ a b c, c ≠ a * b → P c ≫ (Δ ≫ (P a ⊗ₘ P b)) = 0) (a : ι) :
    P a ≫ Δ = Δ ≫ ∑ b, P b ⊗ₘ P (b⁻¹ * a) := by
  have one : (∑ b, ∑ c, P b ⊗ₘ P c) = 𝟙 (X ⊗ X) := by
    simp_rw [← tensor_sum, ← sum_tensor, resolution, id_tensorHom_id]
  have lhs : P a ≫ Δ = ∑ b, P a ≫ Δ ≫ (P b ⊗ₘ P (b⁻¹ * a)) := by
    conv_lhs => rw [← Category.comp_id Δ, ← one]
    simp_rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (b⁻¹ * a)]
    · intro c _ hc
      exact off b c a (fun h => hc (by rw [h, ← mul_assoc, inv_mul_cancel, one_mul]))
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [lhs, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_rhs => rw [← Category.id_comp Δ, ← resolution, Preadditive.sum_comp, Preadditive.sum_comp]
  rw [Finset.sum_eq_single a]
  · rw [Category.assoc]
  · intro c _ hc
    rw [Category.assoc]
    exact off b (b⁻¹ * a) c (by rwa [← mul_assoc, mul_inv_cancel, one_mul])
  · intro h; exact absurd (Finset.mem_univ _) h

end Generic

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

/-- The monoidal structure on `K.Opened₁`. -/
local instance lawsInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance lawsInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance lawsInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

/-- **The projectors on the component are orthogonal idempotents.** -/
theorem projC_mul (d : ℕ) (hd : 0 < d) (h : K.ReaderAction d) (a b : K.Point) :
    K.projC χ d a ≫ K.projC χ d b = if a = b then K.projC χ d a else 0 := by
  rw [projC, projC, ← Functor.map_comp, openedProjector_mul K d hd h a b]
  split_ifs
  · rfl
  · exact (toComponent χ).map_zero _ _

/-- **The projectors on the component resolve the strand.** -/
theorem projC_sum (d : ℕ) (hd : 0 < d) (h : K.UnitReading d) :
    ∑ a, K.projC χ d a = 𝟙 (K.strandC χ) := by
  simp only [projC]
  rw [← Functor.map_sum, openedProjector_sum K d hd h, CategoryTheory.Functor.map_id]

variable [Group K.Point]

/-- **The grading by positions for the unit**: the unit vector lies in the grade of the vacuum label. -/
theorem naturalUnit_of (unit_mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈
    F₁.homSpan .empty (.letter ())) (d : ℕ) (hd : 0 < d) (h : K.ReaderAction d)
    (hv : K.OpenedVacuum χ unit_mem d 1) : K.NaturalUnit χ unit_mem d := by
  intro a
  split_ifs with ha
  · subst ha; exact hv
  · rw [← hv, Category.assoc, projC_mul K χ d hd h, ite_eq_right (Ne.symm ha), Limits.comp_zero]

/-- **The grading by positions for COPY**, from the fusion table: if `P̂_c Δ (P̂_a ⊗ P̂_b) = 0` off `c = a b`, COPY
preserves the total grade. -/
theorem naturalCopy_of (copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
    F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))) (d : ℕ) (hd : 0 < d)
    (h : K.UnitReading d)
    (off : ∀ a b c, c ≠ a * b →
      K.projC χ d c ≫ (K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d b)) = 0) :
    K.NaturalCopy χ copy_mem d :=
  copy_grade_of_off (K.projC χ d) (K.copyC χ copy_mem) (projC_sum K χ d hd h) off

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
