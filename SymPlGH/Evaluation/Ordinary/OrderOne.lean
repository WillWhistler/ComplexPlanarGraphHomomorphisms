module

public import SymPlGH.Evaluation.Ordinary.Twins
public import SymPlGH.Problem.EdgeScaleAlgorithm
public import SymPlGH.Problem.CommonMomentFactorProgram
public import SymPlGH.Hardness.Ordinary.Normalize

/-!
# Order one

At `q = 1` the edge has rank one, and the value is the
product over vertices of `∑_x β_x^{deg v}` (Lemma 6.4). This settles evaluation at an
ordinary sheet of order one, in either parity branch.

* `value_eq_degreeScalarProduct`: a product table `M(x, y) = v_x v_y` has
  value `∏_v ∑_x v_x^{deg v}`.
* `hasPolynomialTimeAlgorithm_of_orderOne`: an ordinary presentation with a
  lift of order one is in FP. After the edge scale by the inverse of one
  diagonal entry the table is `v_x v_y` with `v_x = M(x, x₀)/M(x₀, x₀)`, all
  in the coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly PlanarHom.Complexity
open scoped BigOperators

variable {q : ℕ}

/-- **Rank one** (Lemma 6.4). -/
theorem value_eq_degreeScalarProduct (P : Presentation q) (v : Fin q → P.field.K)
    (product : ∀ x y, P.interaction.table x y = v x * v y) (input : PlaneGraphInput) :
    value P input = degreeScalarProduct P (fun n => ∑ x, v x ^ n) input := by
  classical
  rw [value_eq_inputGraph]
  unfold degreeScalarProduct
  change _ = ∏ w, ∑ x, v x ^ (inputGraph input).degree w
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [product]
  exact (MultiGraph.prod_pow_degree (inputGraph input) (fun w => v (τ w))).symm

/-- The power sums of fixed field elements are computed from a unary
exponent. -/
theorem fp_powerSum (P : Presentation q) (v : Fin q → P.field.K) :
    FP BitEncoding.unaryNat (numberFieldEncoding P.field.planarHomBasis)
      (fun n => ∑ x, v x ^ n) := by
  classical
  suffices h : ∀ S : Finset (Fin q), FP BitEncoding.unaryNat
      (numberFieldEncoding P.field.planarHomBasis) (fun n => ∑ x ∈ S, v x ^ n) from h _
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simpa using fp_const BitEncoding.unaryNat (numberFieldEncoding P.field.planarHomBasis) 0
  | insert x S hx ih =>
    have pair := ((PlanarHom.FixedPowerMachines.fp_power P.field.planarHomBasis (v x)).pair ih).comp
      (PlanarHom.FixedFieldArithmetic.fp_addition P.field.planarHomBasis)
    refine pair.congr fun n => ?_
    rw [Finset.sum_insert hx]
    rfl

/-- **Order one** (Lemma 6.4): an ordinary presentation with a lift of
order one is in FP. -/
theorem hasPolynomialTimeAlgorithm_of_orderOne (P : Presentation q)
    (L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (order : L.order = 1) : HasPolynomialTimeAlgorithm P := by
  classical
  have single : ∀ a b : Fin L.order, a = b := fun a b => by
    apply Fin.ext
    have := a.isLt
    have := b.isLt
    omega
  obtain ⟨x0⟩ : Nonempty (Fin q) := by
    have card := L.row_card ⟨0, L.order_pos⟩
    have : 0 < Fintype.card {x // L.rowClass x = ⟨0, L.order_pos⟩} := card ▸ L.rowSize_pos
    obtain ⟨⟨x, _⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨x⟩
  set c := L.core (L.rowClass x0) (L.rowClass x0)
  have entry : ∀ x y, P.field.complexEmbedding (P.interaction.table x y) = L.scale * L.rowPhase x * L.rowPhase y * c := by
    intro x y
    rw [OrdinaryLift.entry' L, single (L.rowClass x) (L.rowClass x0),
      single (L.rowClass y) (L.rowClass x0)]
  have hc : c ≠ 0 := SymPlGH.Hardness.Ordinary.IsTorsion.ne_zero (L.core_torsion _ _)
  have hβ : ∀ x, L.rowPhase x ≠ 0 := fun x => SymPlGH.Hardness.Ordinary.IsTorsion.ne_zero
    (L.rowPhase_torsion x)
  set s := P.interaction.table x0 x0
  have hs : s ≠ 0 := by
    intro zero
    have := entry x0 x0
    rw [show P.interaction.table x0 x0 = 0 from zero, map_zero] at this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero L.scale_ne_zero (hβ x0)) (hβ x0)) hc this.symm
  let v : Fin q → P.field.K := fun x => P.interaction.table x x0 / s
  have product : ∀ x y, (P.edgeScale s⁻¹).interaction.table x y = v x * v y := by
    intro x y
    apply P.field.complexEmbedding_injective
    change P.field.complexEmbedding (s⁻¹ * P.interaction.table x y) = P.field.complexEmbedding (P.interaction.table x x0 / s * (P.interaction.table y x0 / s))
    simp only [map_mul, map_inv₀, map_div₀]
    rw [show s = P.interaction.table x0 x0 from rfl, entry, entry, entry, entry]
    have := L.scale_ne_zero
    have := hβ x0
    field_simp
  have fp : FP publicInputBits (numberFieldEncoding P.field.planarHomBasis)
      (value (P.edgeScale s⁻¹)) := by
    have h := degreeScalarProduct_publicFP_of_local (P.edgeScale s⁻¹) (fun n => ∑ x, v x ^ n)
      (fp_powerSum (P.edgeScale s⁻¹) v)
    exact h.congr fun input => (value_eq_degreeScalarProduct (P.edgeScale s⁻¹) v product input).symm
  exact (edgeScale_hasPolynomialTimeAlgorithm_iff P s⁻¹ (inv_ne_zero hs)).mp
    (hasPolynomialTimeAlgorithm_of_fp_publicValue _ fp)

end SymPlGH.Evaluation.Ordinary
