module

public import SymPlGH.Paper.Witnesses.OrdinaryPinInput
public import SymPlGH.Evaluation.Parity.SortedCriterion

/-!
# The pinned ordinary value as a class sum, and the conjugate bundle

Section 48 and Section 16. For an ordinary sheet `D(x, y) = c β_x β_y S(i x, i y)`
and consistent pins, the pinned value is `c^{|E|}` times the class sum with one core entry per
edge, in which a vertex `v` of class `a` carries `∑_{i x = a} τ_v(x) β_x^{deg v}` (`τ_v` the
indicator of the prescribed colour at a pinned vertex, one at a free vertex). This is the left
side of the value identity of the Eulerian replacement (`paidQuery_value`).

The conjugate of an entry of `Λ` is a fixed scalar times a power of it (`exists_regular_bundle`),
since the entries of `Λ` are unimodular and their powers at a period are one constant.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Hardness.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.ProjectingSpider
open scoped BigOperators Matrix

variable {q : ℕ} (P : Presentation q) (L : OrdLift P)

/-- The weight of the class `a` at the vertex `v` of a pinned input: the sum over the colours of
class `a` agreeing with the pins at `v` of `β_x^{deg v}`. -/
def classPinWeight (input : PinnedFaceInput q) (v : Fin input.graph.vertices) (a : Fin L.order) :
    ℂ :=
  ∑ x, if L.rowClass x = a then pinWeight input.pinOf v x * L.rowPhase x ^
    (input.graph.toGraph input.valid).degree v else 0

/-- **The pinned ordinary value as a class sum** (Section 48): with consistent pins,
`Z_M(G; τ)` is `c^{|E|}` times the sum over class colourings of the core entries at the edges and
the class weights at the vertices. -/
theorem pinnedValue_classSum (input : PinnedFaceInput q) (h : input.Consistent) :
    P.field.complexEmbedding (pinnedValue P input) =
      L.scale ^ input.graph.edges.length *
        ∑ c : Fin input.graph.vertices → Fin L.order,
          (∏ e, L.core (c ((codeGraph input.graph input.valid).src e))
            (c ((codeGraph input.graph input.valid).dst e))) *
            ∏ v, classPinWeight P L input v (c v) := by
  rw [pinnedValue_eq_weightedValue P input h]
  have hmap : P.field.complexEmbedding (weightedValue (input.graph.toGraph input.valid)
      (Matrix.of P.interaction.table) (pinWeight input.pinOf)) =
      weightedValue (input.graph.toGraph input.valid)
        (Matrix.of fun x y => P.field.complexEmbedding (P.interaction.table x y))
        (pinWeight input.pinOf) := by
    unfold weightedValue
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    unfold pinWeight
    cases input.pinOf v <;> simp [apply_ite]
  rw [hmap, weightedValue_sheet (input.graph.toGraph input.valid) _ L.core L.rowClass L.rowPhase
      L.scale]
  · rw [Fintype.card_fin]
    rfl
  · intro x y
    simp only [Matrix.of_apply]
    rw [L.entry, ← L.class_eq, ← L.phase_eq]

variable {L} (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order) (frt : (EdgeProblem.ordinary P).FRT)
  (G Λ : Matrix (Fin L.order) (Fin L.order) ℂ) (hΛ : Λ = (Real.sqrt L.order : ℂ) • G)
  (hGu : Gᴴ * G = 1) (tri : TriangleLaw L.core G)

/-- A unimodular entry whose conjugate has the power `s` at a positive period `p` has conjugate
`s` times its power `p - 1`. -/
theorem star_eq_of_pow {z s : ℂ} {p : ℕ} (hp : 0 < p) (unit : z * star z = 1)
    (hs : star z ^ p = s) :
    star z = s * z ^ (p - 1) := by
  have hz : z ≠ 0 := fun h0 => by rw [h0, zero_mul] at unit; exact zero_ne_one unit
  have hinv : star z = z⁻¹ := eq_inv_of_mul_eq_one_right unit
  have hs0 : s ≠ 0 := by rw [← hs]; exact pow_ne_zero _ (star_ne_zero.mpr hz)
  have hpow : z ^ p = s⁻¹ := by rw [← hs, hinv, inv_pow, inv_inv]
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel, hinv]
  rw [pow_succ] at hpow
  field_simp
  have e1 : (z ^ p' * z) * s = 1 := by rw [hpow, inv_mul_cancel₀ hs0]
  linear_combination -e1

include hdiag h2 frt hΛ hGu tri in
/-- **The conjugate bundle**: the conjugate of an entry of `Λ` is a fixed nonzero scalar times its
power `p - 1`, for a period `p` at least two. -/
theorem exists_regular_bundle :
    ∃ period : ℕ, 2 ≤ period ∧ ∃ payment : ℂ, payment ≠ 0 ∧
      ∀ i j, star (Λ i j) = payment * Λ i j ^ (period - 1) := by
  obtain ⟨p, hp, s, hs⟩ := exists_regular_pow_const L hdiag h2 frt G Λ hΛ hGu tri
  have unit := regular_unit L hdiag h2 frt G Λ hΛ hGu tri
  let i0 : Fin L.order := ⟨0, L.order_pos⟩
  have hz : Λ i0 i0 ≠ 0 := fun h0 => by
    have := unit i0 i0; rw [h0, zero_mul] at this; exact zero_ne_one this
  have hs0 : s ≠ 0 := by rw [← hs i0 i0]; exact pow_ne_zero _ (star_ne_zero.mpr hz)
  refine ⟨2 * p, by omega, s ^ 2, pow_ne_zero _ hs0, fun i j => ?_⟩
  exact star_eq_of_pow (by omega) (unit i j) (by rw [pow_mul', hs])

end SymPlGH.Paper.Witnesses
