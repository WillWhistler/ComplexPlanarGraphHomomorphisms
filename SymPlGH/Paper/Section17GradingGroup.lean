module

public import SymPlGH.Evaluation.Symmetric.LiftComponent
public import SymPlGH.Evaluation.Symmetric.CodeMonodromy

/-!
# Lemma 17.15: the grading group

Lemma 17.15, all three clauses in one statement (`gradingGroup`). On every unit component `χ` of the first opening of
an ordinary sheet, for a physical rule on the copy basis of its code, there are opened grades `G` labelled by all the
points, with:
* (a) a group law on the grades, whose unit is the zero grade (`P̂_1 η = η` for the unit `η` of the strand), and
  `|Γ| ((P̂_γ ⊗ P̂_γ') cp*)* ((P̂_γ ⊗ P̂_γ') cp*) = P̂_{γ γ'}`, that is `cp* P̂⁽¹⁾_γ P̂⁽²⁾_γ' cp = |Γ|⁻¹ P̂_{γ γ'}`;
* (b) the group is abelian;
* (c) the square of the four-cycle (the double crossing of two strands) is the scalar `β(γ, γ')` on the range of
  `P̂⁽¹⁾_γ P̂⁽²⁾_γ'`, and `β` is symmetric and multiplicative in each argument.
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

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
  (scale : L.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M)

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
attribute [local instance] component_congruence
attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal
  componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

/-- **Lemma 17.15 (the grading group)**, on every unit component `χ`: opened grades `G` labelled by all the points,
with (a) the group law, the zero grade as its unit and the coisometry
`|Γ| ((P̂_γ ⊗ P̂_γ') cp*)* ((P̂_γ ⊗ P̂_γ') cp*) = P̂_{γ γ'}`; (b) the group abelian; (c) the double crossing equal to
the scalar `β(γ, γ') = G.z γ γ'` on the range of `P̂_γ ⊗ P̂_γ'`, with `β` symmetric and multiplicative in each
argument. -/
theorem gradingGroup_core {x₀ : Fin (copyCoordinates (liftKin L hdiag scale frt)).k}
    (Dr : PhysicalRule (liftKin L hdiag scale frt) _ x₀) (χ : Dr.realization.toData.ComponentDatum) :
    ∃ G : Dr.realization.toData.OpenedGrades χ, Function.Surjective G.label ∧
      -- (a) the zero grade is the unit of the law
      Dr.realization.toData.inComponent χ (strandUnit _ G.unit_mem) ≫ G.P 1 =
        Dr.realization.toData.inComponent χ (strandUnit _ G.unit_mem) ∧
      -- (a) the product of the parts of grades `γ, γ'` is `|Γ|^{-1/2}` times a coisometry onto grade `γ γ'`
      (∀ a b : G.Γ, (Fintype.card G.Γ : ℂ) •
        ((Dr.realization.toData.componentDagger χ).adjoint ((G.P a ⊗ₘ G.P b) ≫
            (Dr.realization.toData.componentDagger χ).adjoint
              (Dr.realization.toData.inComponent χ (strandCopy _ G.copy_mem))) ≫
          ((G.P a ⊗ₘ G.P b) ≫ (Dr.realization.toData.componentDagger χ).adjoint
              (Dr.realization.toData.inComponent χ (strandCopy _ G.copy_mem)))) = G.P (a * b)) ∧
      -- (b) the group is abelian
      (∀ a b : G.Γ, a * b = b * a) ∧
      -- (c) the square of the four-cycle is the scalar `β = G.z` on the range of `P̂_γ ⊗ P̂_γ'`
      (∀ a b : G.Γ, (G.P a ⊗ₘ G.P b) ≫ (β_ _ _).hom ≫ (β_ _ _).hom = G.z a b • (G.P a ⊗ₘ G.P b)) ∧
      -- (c) `β` is symmetric and multiplicative in each argument
      (∀ a b : G.Γ, G.z a b = G.z b a) ∧
      (∀ a b c : G.Γ, G.z (a * b) c = G.z a c * G.z b c) ∧
      (∀ a b c : G.Γ, G.z a (b * c) = G.z a b * G.z a c) :=
  (lift_exists_openedGrades_label L hdiag scale frt Dr χ).imp fun G hG =>
    ⟨hG, G.unit_grade, G.coisometry, mul_comm, G.monodromy, G.z_symm, G.bichar_left, G.bichar_right⟩

end SymPlGH.Paper.Section17
