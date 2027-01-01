module

public import SymPlGH.Hardness.Ordinary.Chart.PowerSums
public import SymPlGH.Hardness.Ordinary.OddLines
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional

/-!
# Rigidity of convergent families on finitely many lines

Lemma 35.7 (the near-identity lemma), in the
form used by the separation step. If the invertible members of a family of
matrices lie on finitely many lines and a rescaling of the family tends to
the identity, then late members are scalar (`eventually_scalar_of_lines`):
a line through a non-scalar matrix is a closed set missing the identity.
An exponential sum `Σ_μ d_μ μ^n` vanishing for all large `n`, with distinct
nonzero `μ`, has zero coefficients (`coeff_eq_zero_of_eventually`, by the Vandermonde determinant).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Hardness.Ordinary Filter Topology
open scoped BigOperators Matrix

/-- **Rigidity** (Lemma 35.7). -/
theorem eventually_scalar_of_lines {n K ι : Type} [Fintype n] [DecidableEq n] [Field K]
    (emb : K →+* ℂ) (F : Finset (Matrix n n K)) {l : Filter ι} (Y : ι → Matrix n n K)
    (hlines : ∀ i, IsUnit (Y i) → ∃ G ∈ F, Y i ∈ scalarLine G) (κ : ι → ℂ)
    (hlim : Tendsto (fun i => κ i • (Y i).map emb) l (𝓝 1)) :
    ∀ᶠ i in l, ∃ c : ℂ, (Y i).map emb = c • (1 : Matrix n n ℂ) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Eventually.of_forall fun _ => ⟨0, by ext a; exact hn.elim a⟩
  -- eventually invertible
  have hdet : ∀ᶠ i in l, (κ i • (Y i).map emb).det ≠ 0 := by
    have hc : Tendsto (fun i => (κ i • (Y i).map emb).det) l (𝓝 (1 : Matrix n n ℂ).det) :=
      (continuous_id.matrix_det.tendsto _).comp hlim
    rw [Matrix.det_one] at hc
    exact hc.eventually_ne one_ne_zero
  -- eventually off every line through a non-scalar matrix
  have hoff : ∀ G ∈ F, ∀ᶠ i in l, (¬ ∃ d : ℂ, G.map emb = d • (1 : Matrix n n ℂ)) →
      κ i • (Y i).map emb ∉ Submodule.span ℂ {G.map emb} := by
    intro G _
    by_cases hG : ∃ d : ℂ, G.map emb = d • (1 : Matrix n n ℂ)
    · exact Eventually.of_forall fun _ h => absurd hG h
    · have hcl : IsClosed (Submodule.span ℂ {G.map emb} : Set (Matrix n n ℂ)) :=
        Submodule.isClosed_of_finiteDimensional _
      have h1 : (1 : Matrix n n ℂ) ∉ Submodule.span ℂ {G.map emb} := by
        intro h
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
        have ht0 : t ≠ 0 := by
          rintro rfl
          rw [zero_smul] at ht
          have := congrFun (congrFun ht (Classical.arbitrary n)) (Classical.arbitrary n)
          simp at this
        exact hG ⟨t⁻¹, by rw [← ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]⟩
      exact (hlim.eventually (hcl.isOpen_compl.mem_nhds h1)).mono fun _ h _ => h
  filter_upwards [hdet, (Finset.eventually_all F).2 hoff] with i hi hF
  have hY : IsUnit (Y i) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    apply hi
    rw [Matrix.det_smul, show (Y i).map emb = emb.mapMatrix (Y i) from rfl, ← RingHom.map_det,
      h0, map_zero, mul_zero]
  obtain ⟨G, hG, c, hc⟩ := hlines i hY
  by_cases hGs : ∃ d : ℂ, G.map emb = d • (1 : Matrix n n ℂ)
  · obtain ⟨d, hd⟩ := hGs
    refine ⟨emb c * d, ?_⟩
    rw [hc]
    ext a b
    have := congrFun (congrFun hd a) b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul] at this ⊢
    rw [this]; ring
  · exfalso
    apply hF G hG hGs
    rw [hc]
    have : κ i • (c • G).map emb = (κ i * emb c) • G.map emb := by
      ext a b; simp [Matrix.map_apply, mul_assoc]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- **The Vandermonde argument, late exponents**: an exponential sum with distinct nonzero
bases vanishing at all large exponents has zero coefficients. -/
theorem coeff_eq_zero_of_eventually (S : Finset ℂ) (hS : ∀ μ ∈ S, μ ≠ 0) (d : ℂ → ℂ) (N : ℕ)
    (h : ∀ n, N ≤ n → ∑ μ ∈ S, d μ * μ ^ n = 0) : ∀ μ ∈ S, d μ = 0 := by
  have := eq_zero_of_powerSums S (fun μ => d μ * μ ^ N) (fun n => by
    rw [← h (n + N) (by omega)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pow_add]; ring)
  intro μ hμ
  exact (mul_eq_zero.mp (this μ hμ)).resolve_right (pow_ne_zero _ (hS μ hμ))

end SymPlGH.Hardness.Ordinary.Chart
