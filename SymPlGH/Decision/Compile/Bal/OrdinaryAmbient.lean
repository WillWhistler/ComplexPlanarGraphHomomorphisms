module

public import SymPlGH.Decision.Compile.Bal.OrdinaryBranchB
public import SymPlGH.Decision.Spaces.Pair.EnvelopeOrdinary
public import SymPlGH.Evaluation.Symmetric.LiftComponent
public import SymPlGH.Evaluation.Ordinary.Normal

/-!
# The ambient of the ordinary branch at a code

See Section 43.

An ordinary sheet with finite raw type has a normal form: after an edge scale `s ≠ 0` it has a lift with
scale one and core diagonal one, and the scaled matrix keeps finite raw type
(`exists_ordinaryNormalLift`). On the normal form there is a linear physical rule on the copy basis of the
code, its realization has a unit component, every unit component carries opened grades
(`lift_exists_openedGrades`) and has finite Hom spaces (`component_finiteDimensional`). The matrix
envelope of that component is then the ambient of the ordinary branch with no further hypothesis: detector
data, conjugate detectors, orthogonal sums natural for the passage, row states, finite Hom spaces and a
simple unit of `Tc`. So the bounded completeness of the branch rests only on the realization and row data
of Theorem 43.4 at these ambients (`ordinary_branchCompleteB_of_rows`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Decision.Branch
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.MatrixEnvelope SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Hardness.Ordinary
open SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)
open SymPlGH.GHStatement SymPlGH.CompactOpening SymPlGH.Tensor.Opening

/-- **The normal form of an ordinary sheet** (Theorem 17.1): an edge scale `s ≠ 0` and a lift of the
scaled matrix with scale one and core diagonal one. -/
theorem exists_ordinaryNormalLift {q : ℕ} (P : Presentation q) (hS : (EdgeProblem.ordinary P).IsSheet) :
    ∃ s : P.field.K, s ≠ 0 ∧ ∃ Lf : OrdinaryLift fun x y =>
        P.field.complexEmbedding ((s • Matrix.of P.interaction.table) x y),
      (∀ a, Lf.core a a = 1) ∧ Lf.scale = 1 := by
  obtain ⟨L0⟩ := hS
  rcases isEmpty_or_nonempty (Fin q) with hq | ⟨⟨x0⟩⟩
  · exact ⟨1, one_ne_zero,
      { normalizeLift L0 with
        scale := 1
        scale_ne_zero := one_ne_zero
        entry := fun x => isEmptyElim x },
      normalizeLift_core_diag L0, rfl⟩
  set N := normalizeLift L0
  set s := P.interaction.table x0 x0
  have embs : P.field.complexEmbedding s = N.scale * N.rowPhase x0 * N.rowPhase x0 := by
    have h := N.entry x0 x0
    rw [← N.phase_eq, ← N.class_eq, normalizeLift_core_diag, mul_one] at h
    exact h
  have hβ0 : N.rowPhase x0 ≠ 0 := IsTorsion.ne_zero (N.rowPhase_torsion x0)
  have hs : s ≠ 0 := by
    intro zero
    rw [zero, map_zero] at embs
    exact N.scale_ne_zero (by
      have := embs.symm
      simp only [mul_eq_zero, hβ0, or_false] at this
      exact this)
  set γ := (N.rowPhase x0)⁻¹
  have hγ : IsTorsion γ := IsTorsion.inv (N.rowPhase_torsion x0)
  have hu : P.field.complexEmbedding s⁻¹ * N.scale = γ * γ := by
    rw [map_inv₀, embs]
    simp only [γ]
    field_simp [N.scale_ne_zero, hβ0]
  have hD : ∀ x y, P.field.complexEmbedding ((s⁻¹ • Matrix.of P.interaction.table) x y) =
      P.field.complexEmbedding s⁻¹ * P.field.complexEmbedding (P.interaction.table x y) :=
    fun x y => map_mul _ _ _
  exact ⟨s⁻¹, inv_ne_zero hs, rescaleLift N hγ hu hD, normalizeLift_core_diag L0, rfl⟩

/-- A code on the ordinary odd branch is in ordinary mode. -/
theorem ordinary_of_branchOf {c : SheetCode} (h : branchOf c = .ordinaryOdd) : c.ordinary = true := by
  revert h
  unfold branchOf
  cases orderOneB c <;> cases c.ordinary <;> cases oddB c <;> simp

/-- The monoidal structure on `K.Opened₁`. -/
local instance oaInst1 {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : SymPlGH.Evaluation.Structural.CodeOpeningInput Φ.passage}
    (K : CodeOpeningData Φ Kin) : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance oaInst2 {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : SymPlGH.Evaluation.Structural.CodeOpeningInput Φ.passage}
    (K : CodeOpeningData Φ Kin) : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance oaInst3 {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : SymPlGH.Evaluation.Structural.CodeOpeningInput Φ.passage}
    (K : CodeOpeningData Φ Kin) : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq
attribute [local instance] matBraided

end SymPlGH.Decision.Compile.Bal
