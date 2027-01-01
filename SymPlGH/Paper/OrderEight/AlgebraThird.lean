module

public import SymPlGH.Paper.OrderEight.AlgebraSupport

/-!
# Step 4: the third differences of the phase

For `x` in the support and `y₁, y₂, y₃ ∈ S`, choose `g_x` with `L g_x = ν(x) + λ₀` and `g_j` with
`L g_j = ν(y_j)`. By the rule for `ν` of a sum one may take, at `x + y_T`,

  `g(x + y_T) = g_x + ∑_{j ∈ T} (g_j + x ∘ y_j) + ∑_{j < l ∈ T} y_j ∘ y_l`.

Expanding `q` of a sum, every product of cuts that does not involve all three of `y₁, y₂, y₃`
cancels in the alternating sum, and the linear term contributes nothing. What remains is a sum
over the edges of a function `ρ` of the eight bits of `x, y₁, y₂, y₃` at the two ends. At each
of the `256` arguments `ρ` is twice a sum of ten terms `(m(a) + m(b))(a_j + b_j)`, `m` a monomial
in the four bits; summed over the edges each such term is the cut form of a vector with a
harmonic vector, hence even. So

  `Δ³ψ(x; y₁, y₂, y₃) ≡ t₃ + 2 t₄ (mod 4)`,  `t₃ = |δy₁ ∩ δy₂ ∩ δy₃|`,
  `t₄ = |δx ∩ δy₁ ∩ δy₂ ∩ δy₃|`,

on every multigraph.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E)

/-- The local identity behind the third differences: at each of the `256` arguments, the
edge term `ρ(a, b)` is twice the sum of the ten terms `(m(a) + m(b))(a_j + b_j)` for the pairs
`(y₂y₃, 1), (y₁y₃, 2), (y₁y₂, 3), (y₁y₂y₃, j) (j = 0,1,2,3), (xy₂y₃, 1), (xy₁y₃, 2), (xy₁y₂, 3)`;
here index `0` is the bit of `x` and `1, 2, 3` those of `y₁, y₂, y₃`. -/
theorem third_local (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ZMod 2) :
    (lift (a₀ + a₁ + a₂ + a₃) * lift (b₀ + b₁ + b₂ + b₃) -
        lift (a₀ + a₁ + a₂) * lift (b₀ + b₁ + b₂) - lift (a₀ + a₁ + a₃) * lift (b₀ + b₁ + b₃) -
        lift (a₀ + a₂ + a₃) * lift (b₀ + b₂ + b₃) + lift (a₀ + a₁) * lift (b₀ + b₁) +
        lift (a₀ + a₂) * lift (b₀ + b₂) + lift (a₀ + a₃) * lift (b₀ + b₃) -
        lift a₀ * lift b₀) -
      (twice ((a₀ * a₁ + b₀ * b₁) * (a₂ * a₃ + b₂ * b₃)) +
        twice ((a₀ * a₂ + b₀ * b₂) * (a₁ * a₃ + b₁ * b₃)) +
        twice ((a₀ * a₃ + b₀ * b₃) * (a₁ * a₂ + b₁ * b₂)) +
        twice ((a₁ * a₂ + b₁ * b₂) * (a₁ * a₃ + b₁ * b₃)) +
        twice ((a₁ * a₂ + b₁ * b₂) * (a₂ * a₃ + b₂ * b₃)) +
        twice ((a₁ * a₃ + b₁ * b₃) * (a₂ * a₃ + b₂ * b₃))) +
      ((lift (a₂ * a₃) + lift (b₂ * b₃)) * (lift a₁ + lift b₁) +
        (lift (a₁ * a₃) + lift (b₁ * b₃)) * (lift a₂ + lift b₂) +
        (lift (a₁ * a₂) + lift (b₁ * b₂)) * (lift a₃ + lift b₃)) =
    lift ((a₁ + b₁) * ((a₂ + b₂) * (a₃ + b₃))) +
      2 * lift ((a₀ + b₀) * ((a₁ + b₁) * ((a₂ + b₂) * (a₃ + b₃)))) +
      twice ((a₂ * a₃ + b₂ * b₃) * (a₁ + b₁) + (a₁ * a₃ + b₁ * b₃) * (a₂ + b₂) +
        (a₁ * a₂ + b₁ * b₂) * (a₃ + b₃) + (a₁ * a₂ * a₃ + b₁ * b₂ * b₃) * (a₀ + b₀) +
        (a₁ * a₂ * a₃ + b₁ * b₂ * b₃) * (a₁ + b₁) + (a₁ * a₂ * a₃ + b₁ * b₂ * b₃) * (a₂ + b₂) +
        (a₁ * a₂ * a₃ + b₁ * b₂ * b₃) * (a₃ + b₃) + (a₀ * a₂ * a₃ + b₀ * b₂ * b₃) * (a₁ + b₁) +
        (a₀ * a₁ * a₃ + b₀ * b₁ * b₃) * (a₂ + b₂) + (a₀ * a₁ * a₂ + b₀ * b₁ * b₂) * (a₃ + b₃)) := by
  revert a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
  decide

omit [Fintype V] in
/-- One step of the choice of `g`: from `z` to `z + y`. -/
theorem laplacian_step {lam₀ z g y gy : V → ZMod 2} (hz : IsHarmonic G z) (hy : IsHarmonic G y)
    (hg : laplacian G g = halfLaplacian G z + lam₀) (hgy : laplacian G gy = halfLaplacian G y)
    {g' : V → ZMod 2} (hg' : g' = g + (gy + z * y)) :
    laplacian G g' = halfLaplacian G (z + y) + lam₀ := by
  rw [hg', laplacian_add, laplacian_add, hg, hgy, halfLaplacian_add G hz hy]
  abel

/-- **Lemma (third differences of the phase).** On every multigraph, for `x` in the support and
`y₁, y₂, y₃` in the radical `S`, `Δ³ψ(x; y₁, y₂, y₃) ≡ t₃ + 2 t₄ (mod 4)`. -/
theorem thirdDiff_phase {lam₀ : V → ZMod 2} (h₀ : IsCutCharacter G lam₀) {x : V → ZMod 2}
    (hx : InSupport G x) {y₁ y₂ y₃ : V → ZMod 2} (h₁ : y₁ ∈ radical G) (h₂ : y₂ ∈ radical G)
    (h₃ : y₃ ∈ radical G) :
    thirdDiff (phase G lam₀) x y₁ y₂ y₃ =
      (cutCount G ![y₁, y₂, y₃] : ZMod 4) + 2 * (cutCount G ![x, y₁, y₂, y₃] : ZMod 4) := by
  have hxh : IsHarmonic G x := hx.1
  have hy₁ : IsHarmonic G y₁ := radical_harmonic G h₁
  have hy₂ : IsHarmonic G y₂ := radical_harmonic G h₂
  have hy₃ : IsHarmonic G y₃ := radical_harmonic G h₃
  have hrad : ∀ y ∈ radical G, ∃ g, laplacian G g = halfLaplacian G y := fun y hy =>
    exists_laplacian_eq G _ fun r hr => radical_pairing G hy hr
  obtain ⟨gx, hgx⟩ := exists_phaseVector G h₀ hx
  obtain ⟨g₁, hg₁⟩ := hrad y₁ h₁
  obtain ⟨g₂, hg₂⟩ := hrad y₂ h₂
  obtain ⟨g₃, hg₃⟩ := hrad y₃ h₃
  -- the components of `g(x + y_T)`
  set B₁ := g₁ + x * y₁
  set B₂ := g₂ + x * y₂
  set B₃ := g₃ + x * y₃
  set C₁₂ := y₁ * y₂
  set C₁₃ := y₁ * y₃
  set C₂₃ := y₂ * y₃
  have L1 := laplacian_step G hxh hy₁ hgx hg₁ (g' := gx + B₁) rfl
  have L2 := laplacian_step G hxh hy₂ hgx hg₂ (g' := gx + B₂) rfl
  have L3 := laplacian_step G hxh hy₃ hgx hg₃ (g' := gx + B₃) rfl
  have L12 := laplacian_step G (isHarmonic_add G hxh hy₁) hy₂ L1 hg₂
    (g' := gx + B₁ + B₂ + C₁₂) (by
        funext v; simp only [Pi.add_apply, Pi.mul_apply, B₁, B₂, C₁₂]; ring)
  have L13 := laplacian_step G (isHarmonic_add G hxh hy₁) hy₃ L1 hg₃
    (g' := gx + B₁ + B₃ + C₁₃) (by
        funext v; simp only [Pi.add_apply, Pi.mul_apply, B₁, B₃, C₁₃]; ring)
  have L23 := laplacian_step G (isHarmonic_add G hxh hy₂) hy₃ L2 hg₃
    (g' := gx + B₂ + B₃ + C₂₃) (by
        funext v; simp only [Pi.add_apply, Pi.mul_apply, B₂, B₃, C₂₃]; ring)
  have L123 := laplacian_step G (isHarmonic_add G (isHarmonic_add G hxh hy₁) hy₂) hy₃ L12 hg₃
    (g' := gx + B₁ + B₂ + B₃ + C₁₂ + C₁₃ + C₂₃)
    (by funext v; simp only [Pi.add_apply, Pi.mul_apply, B₁, B₂, B₃, C₁₂, C₁₃, C₂₃]; ring)
  unfold thirdDiff
  rw [phase_eq G h₀ L123, phase_eq G h₀ L12, phase_eq G h₀ L13, phase_eq G h₀ L23,
    phase_eq G h₀ L1, phase_eq G h₀ L2, phase_eq G h₀ L3, phase_eq G h₀ hgx]
  simp only [phaseAt]
  -- the expansion of `q` of a sum, and the linear term
  simp only [cutForm_add, cutBilinear_add_left, inner_add_left, twice_add]
  -- the products that involve all of `y₁, y₂, y₃`
  have hg (gj y C : V → ZMod 2) (hy : IsHarmonic G y) (hgj : laplacian G gj = halfLaplacian G y) :
      twice (cutBilinear G gj C) = pairForm G C y := by
    rw [cutBilinear_comm, ← inner_laplacian, hgj, pairForm_eq_twice_inner G C hy]
  have e1 : twice (cutBilinear G B₁ C₂₃) =
      pairForm G C₂₃ y₁ + twice (cutBilinear G (x * y₁) C₂₃) := by
    simp only [B₁, cutBilinear_add_left, twice_add, hg g₁ y₁ C₂₃ hy₁ hg₁]
  have e2 : twice (cutBilinear G B₂ C₁₃) =
      pairForm G C₁₃ y₂ + twice (cutBilinear G (x * y₂) C₁₃) := by
    simp only [B₂, cutBilinear_add_left, twice_add, hg g₂ y₂ C₁₃ hy₂ hg₂]
  have e3 : twice (cutBilinear G B₃ C₁₂) =
      pairForm G C₁₂ y₃ + twice (cutBilinear G (x * y₃) C₁₂) := by
    simp only [B₃, cutBilinear_add_left, twice_add, hg g₃ y₃ C₁₂ hy₃ hg₃]
  -- the ten harmonic terms
  have z : ∀ c y, IsHarmonic G y → twice (cutBilinear G c y) = 0 := fun c y hy => by
    rw [cutBilinear_harmonic G hy, twice_zero]
  have hzero : twice (cutBilinear G (y₂ * y₃) y₁) + twice (cutBilinear G (y₁ * y₃) y₂) +
      twice (cutBilinear G (y₁ * y₂) y₃) + twice (cutBilinear G (y₁ * y₂ * y₃) x) +
      twice (cutBilinear G (y₁ * y₂ * y₃) y₁) + twice (cutBilinear G (y₁ * y₂ * y₃) y₂) +
      twice (cutBilinear G (y₁ * y₂ * y₃) y₃) + twice (cutBilinear G (x * y₂ * y₃) y₁) +
      twice (cutBilinear G (x * y₁ * y₃) y₂) + twice (cutBilinear G (x * y₁ * y₂) y₃) = 0 := by
    rw [z _ _ hy₁, z _ _ hy₂, z _ _ hy₃, z _ _ hxh, z _ _ hy₁, z _ _ hy₂, z _ _ hy₃,
      z _ _ hy₁, z _ _ hy₂, z _ _ hy₃]
    simp
  have key :
      (edgeForm G (x + y₁ + y₂ + y₃) - edgeForm G (x + y₁ + y₂) - edgeForm G (x + y₁ + y₃) -
          edgeForm G (x + y₂ + y₃) + edgeForm G (x + y₁) + edgeForm G (x + y₂) +
          edgeForm G (x + y₃) - edgeForm G x) -
        (twice (cutBilinear G (x * y₁) C₂₃) + twice (cutBilinear G (x * y₂) C₁₃) +
          twice (cutBilinear G (x * y₃) C₁₂) + twice (cutBilinear G C₁₂ C₁₃) +
          twice (cutBilinear G C₁₂ C₂₃) + twice (cutBilinear G C₁₃ C₂₃)) +
        (pairForm G C₂₃ y₁ + pairForm G C₁₃ y₂ + pairForm G C₁₂ y₃) =
      (cutCount G ![y₁, y₂, y₃] : ZMod 4) + 2 * (cutCount G ![x, y₁, y₂, y₃] : ZMod 4) +
        (twice (cutBilinear G (y₂ * y₃) y₁) + twice (cutBilinear G (y₁ * y₃) y₂) +
          twice (cutBilinear G (y₁ * y₂) y₃) + twice (cutBilinear G (y₁ * y₂ * y₃) x) +
          twice (cutBilinear G (y₁ * y₂ * y₃) y₁) + twice (cutBilinear G (y₁ * y₂ * y₃) y₂) +
          twice (cutBilinear G (y₁ * y₂ * y₃) y₃) + twice (cutBilinear G (x * y₂ * y₃) y₁) +
          twice (cutBilinear G (x * y₁ * y₃) y₂) + twice (cutBilinear G (x * y₁ * y₂) y₃)) := by
    simp only [C₁₂, C₁₃, C₂₃, edgeForm, cutBilinear, pairForm, cutCount_cast, twice_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Pi.add_apply, Pi.mul_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one]
    have := third_local (x (G.src e)) (y₁ (G.src e)) (y₂ (G.src e)) (y₃ (G.src e))
      (x (G.dst e)) (y₁ (G.dst e)) (y₂ (G.dst e)) (y₃ (G.dst e))
    simp only [twice_add] at this
    linear_combination this
  rw [hzero, add_zero] at key
  have hev : ∀ C y, IsHarmonic G y → pairForm G C y + pairForm G C y = 0 := fun C y hy => by
    rw [pairForm_eq_twice_inner G C hy, ← twice_add, self_add_self, twice_zero]
  have n₁ := hev C₂₃ y₁ hy₁
  have n₂ := hev C₁₃ y₂ hy₂
  have n₃ := hev C₁₂ y₃ hy₃
  rw [← key, e1, e2, e3]
  linear_combination -n₁ - n₂ - n₃

end SymPlGH.Paper.OrderEight
