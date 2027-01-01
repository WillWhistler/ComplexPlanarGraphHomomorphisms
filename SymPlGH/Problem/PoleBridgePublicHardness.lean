module

public import SymPlGH.Problem.PoleBridgeKernel
public import SymPlGH.Problem.RealizedWeightedPublicClass

/-!
# Public hardness from a paid pole bridge

Both evaluations use the same positive support and bridge interaction.
The first gives every colour unit vertex weight. The second uses the
positive unary. Their weighted classifications recover the individual
unary values from row-class sums.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact
open scoped Matrix

variable {Y : Type*} [Fintype Y] [Nonempty Y]
variable {K : Type} [Field K] [Algebra ℚ K]
variable {count dimension hostColours : ℕ}

/-- If both vertex-weight problems for a regular pole bridge are
paid by the public oracle, distinct positive weight levels force
public Turing hardness. -/
theorem publicHard_of_paid_poleBridge_at_regular_power
    (P : Presentation hostColours)
    (basis : Module.Basis (Fin dimension) ℚ K) (embed : K →ₐ[ℚ] ℂ)
    (A : Matrix (Fin count) Y ℂ) (w : Fin count → ℝ) (k : ℕ)
    (M : Matrix (Fin count) (Fin count) K) (wK : Fin count → K)
    (entries : ∀ i j, embed (M i j) = (poleBridgeKernel A w k i j : ℂ))
    (weights : ∀ i, embed (wK i) = (w i : ℂ))
    (unitQuery : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      publicInputBits.toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => M) Fin.elim0 (fun _ => 1) g.val) (value P))
    (weightQuery : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      publicInputBits.toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => M) Fin.elim0 wK g.val) (value P))
    (flat : ∀ i j, ‖A i j‖ = 1) (positive : ∀ i, 0 < w i)
    (regular : IsRegularPolePower A w k)
    (preserves : ∀ level (z : Fin count → ℂ), z ∈ LinearMap.range A.mulVecLin →
      levelProjector w level *ᵥ z ∈ LinearMap.range A.mulVecLin)
    (distinct : ∃ i j, w i ≠ w j) : IsTuringHard P := by
  obtain ⟨i, j, different⟩ := distinct
  by_contra notHard
  let H := poleBridgeKernel A w k
  have symmetric := poleBridgeKernel_symmetric A w k
  have nonnegative (a b) : 0 ≤ H a b :=
    (poleBridgeKernel_positive A w k flat positive a b).le
  have unitClass := positiveVertexWeightClass_of_realizedPublicFiniteQuery
    P basis embed M (fun _ => 1) H (fun _ => 1) entries (fun _ => by simp)
    symmetric nonnegative (fun _ => zero_lt_one) unitQuery notHard
  have weightClass := positiveVertexWeightClass_of_realizedPublicFiniteQuery
    P basis embed M wK H w entries weights symmetric nonnegative positive weightQuery notHard
  exact different (neutralWeight_eq_of_nonzero_of_positiveVertexWeightClasses
    H symmetric (H i i) (poleBridgeKernel_positive A w k flat positive i i)
    (fun a => poleBridgeKernel_diagonal_constant A w k flat a i) w
    (fun a b => poleBridgeKernel_rows_eq_implies_weight_eq A w flat regular preserves a b)
    unitClass weightClass (poleBridgeKernel_positive A w k flat positive i j).ne')

end SymPlGH.TwoSorted
