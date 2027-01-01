module

public import SymPlGH.Evaluation.Symmetric.CodeVacuumPoints
public import SymPlGH.Evaluation.Symmetric.PointsOfProjection

/-!
# The number of grades times their rank is the rank of the strand

See Lemma 17.15 (`tr(P̂_a) =
d`). Closures against projections summing to the identity add up (`closure_sum_of_total`), and the
native cup of the strand closes to the rank of the strand (`strandCup_norm`). On a unit component with opened grades
the grade projectors of the strand sum to the identity and each closes the included native cup to `d`, while the unit
of the component is not zero; so the number of grades times `d` is the rank of the strand
(`OpenedGrades.card_mul_d`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word OrderedCoordinateMatrix
open scoped Matrix

universe u v

/-- **Closures against projections summing to the identity add up**: if each `p_a` closes `c` to `z` against `c'`,
then `c` closes to `|ι| z` against `c'`. -/
theorem closure_sum_of_total {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [MonoidalPreadditive Q] {ι : Type} [Fintype ι] {X Y : Q} (c : Y ⟶ X ⊗ X) (c' : X ⊗ X ⟶ Y)
    (p : ι → (X ⟶ X)) (hp : ∑ a, p a = 𝟙 X) (z : ℂ) (hz : ∀ a, c ≫ (p a ▷ X) ≫ c' = z • 𝟙 Y) :
    c ≫ c' = ((Fintype.card ι : ℂ) * z) • 𝟙 Y := by
  calc c ≫ c' = c ≫ (𝟙 X ▷ X) ≫ c' := by rw [id_whiskerRight, Category.id_comp]
    _ = c ≫ ((∑ a, p a) ▷ X) ≫ c' := by rw [hp]
    _ = ∑ a, c ≫ (p a ▷ X) ≫ c' := by
        rw [CategoryTheory.sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
    _ = ∑ _a : ι, z • 𝟙 Y := Finset.sum_congr rfl fun a _ => hz a
    _ = ((Fintype.card ι : ℂ) * z) • 𝟙 Y := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}

/-- **The native cup of the strand closes to the rank of the strand.** -/
theorem strandCup_norm :
    strandCup Φ ≫ Φ.rangeDagger.adjoint (strandCup Φ) = (F₁.dim () : ℂ) • 𝟙 (𝟙_ Φ.Ranges) := by
  apply TypedFamily.rread_injective
  rw [TypedFamily.rread_comp, TypedFamily.rread_adjoint, TypedFamily.rread_smul, TypedFamily.rread_id]
  have h : Φ.rread (strandCup Φ) = coevM (Φ.duals.pair ()) := rfl
  rw [h]
  change (coevM (Φ.duals.pair ()))ᴴ * coevM (Φ.duals.pair ()) = (F₁.dim () : ℂ) • (1 : Matrix Unit Unit ℂ)
  ext u v
  simp only [coevM, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, Fintype.sum_prod_type, apply_ite (star : ℂ → ℂ), star_one, star_zero, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  simp

namespace CodeOpeningData

open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable (K : CodeOpeningData Φ Kin)

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

variable {K} {χ : K.ComponentDatum}

/-- **The number of grades times their rank is the rank of the strand** (Lemma 17.19, `dim V = r d`): the grade
projectors sum to the identity and each closes the included native cup of the strand to `d`. -/
theorem OpenedGrades.card_mul_d (G : K.OpenedGrades χ) :
    (Fintype.card G.Γ : ℂ) * (G.d : ℂ) = (F₁.dim () : ℂ) := by
  have hcl : K.inComponent χ (strandCup Φ) ≫ (K.componentDagger χ).adjoint (K.inComponent χ (strandCup Φ)) =
      (F₁.dim () : ℂ) • 𝟙 _ := by
    rw [K.inComponent_adjoint χ, inComponent_comp (K := K) (χ := χ), strandCup_norm, K.inComponent_smul χ,
      inComponent_id (K := K) (χ := χ)]
  have hsum := closure_sum_of_total (K.inComponent χ (strandCup Φ))
    ((K.componentDagger χ).adjoint (K.inComponent χ (strandCup Φ)))
    (fun a => (G.grades.projection a).app ((toComponent χ).obj K.openedStrand)) (G.grades.total _) (G.d : ℂ)
    G.closure
  exact smul_one_unit_inj (component_unit_ne_zero χ) (hsum.symm.trans hcl)

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
