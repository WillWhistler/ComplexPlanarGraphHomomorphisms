module

public import SymPlGH.Paper.Section17GradingGroupGradeZeroLift

/-!
# Lemma 17.15 (the grading group), every clause

`gradingGroup_full`: on every unit component `χ` of the first opening of an ordinary sheet, for a physical rule on
the copy basis of its code, one choice of opened grades `G` labelled by all the points carries every clause of
Lemma 17.15: (a) the group law with the zero grade as its unit and `cp* P̂⁽¹⁾_γ P̂⁽²⁾_γ' cp = |Γ|⁻¹ P̂_{γ γ'}`, the
two displays of eq. (17.cup-grades) at `η ⊗ cp 1` for every number `η`, and eq. (17.grade-zero): the part of total
grade zero `Σ_γ P̂_γ ⊗ P̂_{γ⁻¹}` of two colour wires is `1 ⊗ 𝓔`, where `𝓔` has the matrix `Σ_δ P_δᵀ ⊗ P_δ`, an
orthogonal projection whose fixed vectors are the `vec(X)` of the matrices `X` of the commutant of the grades;
(b) the group is abelian; (c) the double crossing is the scalar `β(γ, γ')` on the range of `P̂⁽¹⁾_γ P̂⁽²⁾_γ'`, and `β`
is symmetric and multiplicative in each argument.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural
open scoped Kronecker Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
  (scale : L.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M)

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
attribute [local instance] component_congruence
attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal
  componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

set_option maxHeartbeats 1000000 in
/-- **Lemma 17.15 (the grading group)**, every clause, on every unit component `χ`, for one choice of opened grades
`G` labelled by all the points:
(a) the zero grade is the unit of the group law, and `|Γ| ((P̂_γ ⊗ P̂_γ') cp*)* ((P̂_γ ⊗ P̂_γ') cp*) = P̂_{γ γ'}`, that
is `cp* P̂⁽¹⁾_γ P̂⁽²⁾_γ' cp = |Γ|⁻¹ P̂_{γ γ'}`; consequently, for every number `η` and the vector `cp 1` of two colour
wires, `(P̂_γ ⊗ P̂_γ')(η ⊗ cp 1) = 0` unless `γ γ' = 1` and `(P̂_γ ⊗ 1)(η ⊗ cp 1) = (1 ⊗ P̂_{γ⁻¹})(η ⊗ cp 1)`
(eq. (17.cup-grades)), and the part of total grade zero of two colour wires is `Σ_γ P̂_γ ⊗ P̂_{γ⁻¹} = 1 ⊗ 𝓔`
(eq. (17.grade-zero)), where the matrix of `𝓔` is `Σ_δ P_δᵀ ⊗ P_δ`, an orthogonal projection whose fixed vectors are
the `vec(X)` of the matrices `X` of the commutant of the grade projections `P_δ`;
(b) the group is abelian;
(c) the double crossing is the scalar `β(γ, γ') = G.z γ γ'` on the range of `P̂_γ ⊗ P̂_γ'`, and `β` is symmetric and
multiplicative in each argument. -/
theorem gradingGroup_full {x₀ : Fin (copyCoordinates (liftKin L hdiag scale frt)).k}
    (Dr : PhysicalRule (liftKin L hdiag scale frt) _ x₀) (χ : Dr.realization.toData.ComponentDatum) :
    ∃ G : Dr.realization.toData.OpenedGrades χ, Function.Surjective G.label ∧
      -- (a) the zero grade is the unit of the law
      Dr.realization.toData.inComponent χ (strandUnit _ G.unit_mem) ≫ G.P 1 =
        Dr.realization.toData.inComponent χ (strandUnit _ G.unit_mem) ∧
      -- (a) `cp* P̂⁽¹⁾_γ P̂⁽²⁾_γ' cp = |Γ|⁻¹ P̂_{γ γ'}`
      (∀ a b : G.Γ, (Fintype.card G.Γ : ℂ) •
        ((Dr.realization.toData.componentDagger χ).adjoint ((G.P a ⊗ₘ G.P b) ≫
            (Dr.realization.toData.componentDagger χ).adjoint
              (Dr.realization.toData.inComponent χ (strandCopy _ G.copy_mem))) ≫
          ((G.P a ⊗ₘ G.P b) ≫ (Dr.realization.toData.componentDagger χ).adjoint
              (Dr.realization.toData.inComponent χ (strandCopy _ G.copy_mem)))) = G.P (a * b)) ∧
      -- (a) eq. (17.cup-grades), first display
      (∀ (η : 𝟙_ (Dr.realization.toData.Component χ) ⟶ 𝟙_ _) (a b : G.Γ), a * b ≠ 1 →
        (η ≫ Dr.realization.toData.inComponent χ (strandUnit _ G.unit_mem) ≫
            Dr.realization.toData.inComponent χ (strandCopy _ G.copy_mem)) ≫
          ((G.grades.projection a).app ((toComponent χ).obj Dr.realization.toData.openedStrand) ⊗ₘ
            (G.grades.projection b).app ((toComponent χ).obj Dr.realization.toData.openedStrand)) = 0) ∧
      -- (a) eq. (17.cup-grades), second display
      (∀ (η : 𝟙_ (Dr.realization.toData.Component χ) ⟶ 𝟙_ _) (a : G.Γ),
        (η ≫ Dr.realization.toData.inComponent χ (strandUnit _ G.unit_mem) ≫
            Dr.realization.toData.inComponent χ (strandCopy _ G.copy_mem)) ≫
          ((G.grades.projection a).app ((toComponent χ).obj Dr.realization.toData.openedStrand) ▷
            (toComponent χ).obj Dr.realization.toData.openedStrand) =
        (η ≫ Dr.realization.toData.inComponent χ (strandUnit _ G.unit_mem) ≫
            Dr.realization.toData.inComponent χ (strandCopy _ G.copy_mem)) ≫
          ((toComponent χ).obj Dr.realization.toData.openedStrand ◁
            (G.grades.projection a⁻¹).app ((toComponent χ).obj Dr.realization.toData.openedStrand))) ∧
      -- (a) eq. (17.grade-zero): the part of total grade zero is `Σ_γ P̂_γ ⊗ P̂_{γ⁻¹}` ...
      ∑ a : G.Γ, ((G.grades.projection a).app ((toComponent χ).obj Dr.realization.toData.openedStrand) ⊗ₘ
          (G.grades.projection a⁻¹).app ((toComponent χ).obj Dr.realization.toData.openedStrand)) =
        (G.grades.projection 1).app ((toComponent χ).obj Dr.realization.toData.openedStrand ⊗
          (toComponent χ).obj Dr.realization.toData.openedStrand) ∧
      -- ... and it is `1 ⊗ 𝓔`
      (G.grades.projection 1).app ((toComponent χ).obj Dr.realization.toData.openedStrand ⊗
          (toComponent χ).obj Dr.realization.toData.openedStrand) =
        Dr.realization.toData.inComponent χ (liftGradeZeroRange L hdiag scale frt) ∧
      -- `𝓔` has the matrix `Σ_δ P_δᵀ ⊗ P_δ`
      (liftTypedFamily L hdiag scale frt).rread (liftGradeZeroRange L hdiag scale frt) =
        ∑ a, ((codeAtomsOf (liftCodeModel L frt)).P a)ᵀ ⊗ₖ (codeAtomsOf (liftCodeModel L frt)).P a ∧
      -- `Σ_δ P_δᵀ ⊗ P_δ` is the orthogonal projection onto `vec` of the commutant of the grades
      GradeZero.gradeZeroMatrix (codeAtomsOf (liftCodeModel L frt)) *
          GradeZero.gradeZeroMatrix (codeAtomsOf (liftCodeModel L frt)) =
        GradeZero.gradeZeroMatrix (codeAtomsOf (liftCodeModel L frt)) ∧
      (GradeZero.gradeZeroMatrix (codeAtomsOf (liftCodeModel L frt)))ᴴ =
        GradeZero.gradeZeroMatrix (codeAtomsOf (liftCodeModel L frt)) ∧
      (∀ X : Matrix (Fin L.order) (Fin L.order) ℂ,
        GradeZero.gradeZeroMatrix (codeAtomsOf (liftCodeModel L frt)) *ᵥ GradeZero.vecM X = GradeZero.vecM X ↔
          ∀ Y ∈ (codeAtomsOf (liftCodeModel L frt)).code, X * Y = Y * X) ∧
      -- (b) the group is abelian
      (∀ a b : G.Γ, a * b = b * a) ∧
      -- (c) the square of the four-cycle is the scalar `β = G.z` on the range of `P̂_γ ⊗ P̂_γ'`
      (∀ a b : G.Γ, (G.P a ⊗ₘ G.P b) ≫ (β_ _ _).hom ≫ (β_ _ _).hom = G.z a b • (G.P a ⊗ₘ G.P b)) ∧
      -- (c) `β` is symmetric and multiplicative in each argument
      (∀ a b : G.Γ, G.z a b = G.z b a) ∧
      (∀ a b c : G.Γ, G.z (a * b) c = G.z a c * G.z b c) ∧
      (∀ a b c : G.Γ, G.z a (b * c) = G.z a b * G.z a c) := by
  obtain ⟨G, hG⟩ := lift_exists_openedGrades_label L hdiag scale frt Dr χ
  obtain ⟨c₁, c₂, c₃⟩ := gradingGroup_cup_grades L hdiag scale frt Dr χ G
  refine ⟨G, hG, G.unit_grade, G.coisometry, c₁, c₂, c₃, ?_, ?_, GradeZero.gradeZeroMatrix_idem _,
    GradeZero.gradeZeroMatrix_hermitian _, GradeZero.gradeZeroMatrix_fixed_iff _ (transpose_mem_code (liftCodeModel L frt)),
    mul_comm, G.monodromy, G.z_symm, G.bichar_left, G.bichar_right⟩
  · unfold liftGradeZeroRange
    exact GradeZero.atom_gradeZero (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
      (lift_four_passageNatural L hdiag frt) (lift_four_naturalLeft L hdiag frt)
      (codeTransportRays_of_lift L hdiag scale frt (liftCodeModel L frt))
      (endRailCoefficients_of_lift L hdiag scale frt (liftCodeModel L frt))
      (transpose_mem_code (liftCodeModel L frt))
      (diagonalFiniteType_of_lift L hdiag scale frt (liftCodeModel L frt)) Dr.realization χ G
      ⟨G.label_injective, hG⟩ ((Fintype.card_fin _).trans (lift_copyCoordinates_k L hdiag scale frt))
  · exact GradeZero.rread_gradeZeroRange (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
      (lift_four_passageNatural L hdiag frt) (lift_four_naturalLeft L hdiag frt)
      (codeTransportRays_of_lift L hdiag scale frt (liftCodeModel L frt))
      (endRailCoefficients_of_lift L hdiag scale frt (liftCodeModel L frt))
      (transpose_mem_code (liftCodeModel L frt))
      (diagonalFiniteType_of_lift L hdiag scale frt (liftCodeModel L frt))

/-- **Lemma 17.15 (the grading group).** The printed statement: `gradingGroup_full`. -/
alias gradingGroup := gradingGroup_full

end SymPlGH.Paper.Section17
