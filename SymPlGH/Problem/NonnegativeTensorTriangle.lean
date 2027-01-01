module

public import SymPlGH.Problem.Positive.PositiveSupportPublicTensor
public import SymPlGH.Problem.RealTableFieldMap

/-!
# A chart-independent inequality for positive-definite nonnegative matrices

The nonnegative classification supplies a tensor product on each
numerical support component. Its coordinate factors contract, so
following a path through a third vertex cannot improve the product
relative to the direct entry and the diagonal entry. The inequality
does not depend on the chosen chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.Boolean
open PlanarHom.RootedRestriction
open PlanarCounting.Statement
open scoped Classical

private theorem tensor_triangle {d : ℕ} (ρ : Fin d → ℝ)
    (bounds : ∀ i, 0 < ρ i ∧ ρ i < 1) (x z y : Cube d) :
    tensor ρ x z * tensor ρ z y ≤ tensor ρ x y := by
  unfold tensor
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro i _
    have nonnegative (a b : Bool) : 0 ≤ W (ρ i) a b := by
      unfold W
      split_ifs
      · exact zero_le_one
      · exact (bounds i).1.le
    exact mul_nonneg (nonnegative _ _) (nonnegative _ _)
  · intro i _
    have square : ρ i * ρ i ≤ 1 :=
      (mul_le_of_le_one_right (bounds i).1.le (bounds i).2.le).trans (bounds i).2.le
    cases x i <;> cases z i <;> cases y i <;> simp [W, square]

/-- A positive-definite exact real matrix that is publicly nonhard
satisfies the multiplicative triangle inequality on its full domain,
including zero entries between separate support components. -/
theorem realNonnegative_triangle_of_publicNonhard {q : ℕ}
    (P : Presentation q) (A : Matrix (Fin q) (Fin q) ℝ)
    (read : ∀ i j, P.field.complexEmbedding (P.interaction.table i j) = (A i j : ℂ))
    (nonnegative : ∀ i j, 0 ≤ A i j)
    (definite : A.PosDef) (notHard : ¬ IsTuringHard P) :
    ∀ i j k, A i j * A j k ≤ A i k * A j j := by
  have hs (i j : Fin q) : A i j = A j i := definite.1.isSymm.apply j i
  have algebraic (i j : Fin q) : IsAlgebraic ℚ (A i j) := by
    apply (isAlgebraic_algebraMap_iff (A := ℂ) RCLike.ofReal_injective).mp
    change IsAlgebraic ℚ (Complex.ofReal (A i j))
    rw [← read i j]
    exact (Algebra.IsAlgebraic.isAlgebraic
      (P.field.intoQbar (P.interaction.table i j))).algHom
      SymPlGH.Bridge.qbarComplexEmbedding.toRatAlgHom
  let L : RealLanguage q 1 0 := RealLanguage.unitLanguage (fun _ => A) (fun _ => algebraic)
  have hreal (i j : Fin q) : ∃ s : ℝ,
      P.field.complexEmbedding (P.interaction.table i j) = (s : ℂ) :=
    ⟨A i j, read i j⟩
  have hL (i j : Fin q) : L.matrices 0 i j =
      (P.field.complexEmbedding (P.interaction.table i j)).re := by
    rw [read]
    rfl
  let φ := realTableLanguageIntoField P.field P.interaction.table hreal L hL (fun _ => rfl)
  have chart := positiveDefinite_supportBlockTensor_of_publicNonhard P L φ
    (realTableLanguage_intoField_matrix P.field P.interaction.table hreal L hL (fun _ => rfl))
    (realTableLanguage_intoField_weight P.field P.interaction.table hreal L hL (fun _ => rfl))
    (fun _ => rfl) hs definite nonnegative notHard
  intro i j k
  by_cases left : A i j = 0
  · rw [left, zero_mul]
    exact mul_nonneg (nonnegative _ _) (nonnegative _ _)
  by_cases right : A j k = 0
  · rw [right, mul_zero]
    exact mul_nonneg (nonnegative _ _) (nonnegative _ _)
  let G := colorSupport A hs
  let c := G.connectedComponentMk j
  have supportMem (x : Fin q) (entry : A x j ≠ 0) : x ∈ c.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    by_cases eq : x = j
    · simp [c, eq]
    · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (show G.Adj x j from ⟨eq, entry⟩)
  have inI : i ∈ c.supp := supportMem i left
  have inJ : j ∈ c.supp := supportMem j (by
    exact (definite.diag_pos (i := j)).ne')
  have inK : k ∈ c.supp := supportMem k (by rwa [hs])
  obtain ⟨d, e, γ, ρ, hγ, bounds, shape⟩ := chart c
  let x := e ⟨i, inI⟩
  let z := e ⟨j, inJ⟩
  let y := e ⟨k, inK⟩
  have hi : A i j = γ * tensor ρ x z := shape ⟨i, inI⟩ ⟨j, inJ⟩
  have hk : A j k = γ * tensor ρ z y := shape ⟨j, inJ⟩ ⟨k, inK⟩
  have hd : A j j = γ := by
    have h := shape ⟨j, inJ⟩ ⟨j, inJ⟩
    change A j j = _ at h
    simpa [tensor, W] using h
  have hr : A i k = γ * tensor ρ x y := shape ⟨i, inI⟩ ⟨k, inK⟩
  rw [hi, hk, hd, hr]
  calc
    _ = (γ * γ) * (tensor ρ x z * tensor ρ z y) := by ring
    _ ≤ (γ * γ) * tensor ρ x y :=
      mul_le_mul_of_nonneg_left (tensor_triangle ρ bounds x z y) (mul_nonneg hγ.le hγ.le)
    _ = _ := by ring

end SymPlGH.GHStatement
