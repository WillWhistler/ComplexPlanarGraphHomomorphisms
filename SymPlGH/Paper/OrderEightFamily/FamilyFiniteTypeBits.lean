module

public import SymPlGH.Paper.OrderEight.AlgebraSupport
public import SymPlGH.Paper.OrderEightFamily.Defs

/-!
# The thirty-two matrices: three bits

The matrix `N = C^{ε,j,k,l}` (`ε = (-1)^e`) over `ℚ(i)`, with entries `i^(familyExponent)`.
Write a colouring of a multigraph as three vectors of bits `(h, y, p)`. Edge by edge, the
exponent is the sum of

* `2 (p_u + p_v)(y_u + y_v) + 2 l (p_u + p_v)`, the only terms with `p`;
* `-q(h)` and `∑_v h_v Λ(y)_v`, with
  `Λ(y)_v = (l + 2k) deg(v) + 2 l deg(v) y_v - ∑_{ends at v} (y_v + y_other)` in `ℤ/4`;
* `θ(y) = (1 + 2e) ∑_{uv} y_u y_v + j ∑_{uv} (y_u + y_v)`.

Sums run over the edge occurrences, loops included, and `deg(v)` counts the ends at `v`, so a loop
counts twice; the identity holds edge by edge for any two endpoint colours, loops need no separate
treatment. Summing over `p` gives `2^n` if `Lap y = l o`, `o` the vector of the parities of the
degrees, and `0` otherwise. For such `y` every `Λ(y)_v` is even, and the sum over `h` is the
conjugate of the Gauss sum `F(λ(y))` of the cut form, `λ(y) = Λ(y)/2`. Hence

  `Z_N(G) = 2^n ∑_{Lap y = l o} i^(θ(y)) conj F(λ(y))`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.OrderEight
open scoped Classical

/-! ### The matrices over `ℚ(i)` -/

/-- **The family** `C^{ε,j,k,l}` over `ℚ(i)`, `ε = (-1)^e`. -/
def familyMatrix (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) : Matrix (Fin 8) (Fin 8) GaussianRat :=
  fun a b => ipow (familyExponent e j k l a b)

theorem familyExponent_symm (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (a b : Fin 8) :
    familyExponent e j k l a b = familyExponent e j k l b a := by
  unfold familyExponent
  rw [exponent_symm a b]
  ring

theorem familyMatrix_symm (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (a b : Fin 8) :
    familyMatrix e j k l a b = familyMatrix e j k l b a := by
  simp only [familyMatrix, familyExponent_symm e j k l a b]

theorem familyMatrix_pow_four (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (a b : Fin 8) :
    familyMatrix e j k l a b ^ 4 = 1 := ipow_pow_four _

/-- The exponent of one edge, by the three roles of the bits. -/
theorem familyExponent_bits (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2)
    (a₀ a₁ a₂ b₀ b₁ b₂ : ZMod 2) :
    familyExponent e j k l (bits.symm (a₀, a₁, a₂)) (bits.symm (b₀, b₁, b₂)) =
      -lift (a₀ + b₀) - (lift a₀ + lift b₀) * (lift a₁ + lift b₁) +
        (1 + 2 * lift e) * (lift a₁ * lift b₁) + j * (lift a₁ + lift b₁) +
        (lift l + 2 * lift k) * (lift a₀ + lift b₀) +
        2 * lift l * (lift a₀ * lift a₁ + lift b₀ * lift b₁) +
        twice ((a₂ + b₂) * (a₁ + b₁) + l * (a₂ + b₂)) := by
  have h4 : (4 : ZMod 4) = 0 := rfl
  have hE : familyExponent e j k l (bits.symm (a₀, a₁, a₂)) (bits.symm (b₀, b₁, b₂)) =
      exponent (bits.symm (a₀, a₁, a₂)) (bits.symm (b₀, b₁, b₂)) +
        2 * lift e * lift a₁ * lift b₁ +
        (j * lift a₁ + 2 * lift k * lift a₀ + lift l * (lift a₀ + 2 * lift a₂ + 2 * lift a₀ * lift a₁)) +
        (j * lift b₁ + 2 * lift k * lift b₀ + lift l * (lift b₀ + 2 * lift b₂ + 2 * lift b₀ * lift b₁)) := by
    simp only [familyExponent, familyPhase, Equiv.apply_symm_apply]
  rw [hE, exponent_bits, twice_add, ← two_lift_mul l, lift_add a₂ b₂]
  linear_combination (lift l * lift a₂ * lift b₂) * h4

/-! ### Degrees, the equation `Lap y = l o`, and the vectors `θ`, `Λ`, `λ` -/

section Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E)

/-- **The parities of the degrees**, `o_v = deg(v) mod 2` (a loop counts twice). -/
def degParity : V → ZMod 2 := fun v => ∑ ed, ends G ed v

/-- The degree `deg(v)` modulo `4`, counting the ends at `v` (a loop counts twice). -/
def degree4 (v : V) : ZMod 4 := ∑ ed, ends4 G ed v

/-- `y` **solves** `Lap y = l o`. -/
def IsLapSolution (l : ZMod 2) (y : V → ZMod 2) : Prop :=
  laplacian G y = fun v => l * degParity G v

/-- **The phase `θ`**: `θ(y) = (1 + 2e) ∑_{uv} y_u y_v + j ∑_{uv} (y_u + y_v)` modulo `4`, over the
edge occurrences (loops included). -/
def famTheta (e : ZMod 2) (j : ZMod 4) (y : V → ZMod 2) : ZMod 4 :=
  (1 + 2 * lift e) * edgeForm G y + j * ∑ ed, (lift (y (G.src ed)) + lift (y (G.dst ed)))

/-- `Λ(y)_v = (l + 2k) deg(v) + 2 l deg(v) y_v - ∑_{ends at v} (y_v + y_other)` in `ℤ/4`. -/
def famLambdaInt (k l : ZMod 2) (y : V → ZMod 2) (v : V) : ZMod 4 :=
  (lift l + 2 * lift k) * degree4 G v + 2 * lift l * degree4 G v * lift (y v) - laplacian4 G y v

/-- **The vector `λ(y)`**, `λ(y)_v = Λ(y)_v / 2 mod 2`; for `Lap y = l o` every `Λ(y)_v` is
even. -/
def famLambda (k l : ZMod 2) (y : V → ZMod 2) : V → ZMod 2 := fun v => half (famLambdaInt G k l y v)

omit [Fintype V] [Fintype E] in
theorem reduce_ends4' (ed : E) (v : V) : reduce (ends4 G ed v) = ends G ed v := by
  simp only [ends4, ends, reduce_add]
  congr 1 <;> split_ifs <;> decide

omit [Fintype V] in
theorem reduce_degree4 (v : V) : reduce (degree4 G v) = degParity G v := by
  simp only [degree4, degParity, reduce_sum, reduce_ends4']

theorem even_of_reduce_eq_zero {z : ZMod 4} (h : reduce z = 0) : z + z = 0 := by
  revert z h; decide

theorem reduce_famLambda_coeff (k l : ZMod 2) (d y : ZMod 4) :
    reduce ((lift l + 2 * lift k) * d + 2 * lift l * d * y) = l * reduce d := by
  revert d y; revert k l; decide

theorem reduce_neg4 (z : ZMod 4) : reduce (-z) = reduce z := by revert z; decide

omit [Fintype V] in
theorem famLambdaInt_even {k l : ZMod 2} {y : V → ZMod 2} (hy : IsLapSolution G l y) (v : V) :
    famLambdaInt G k l y v + famLambdaInt G k l y v = 0 := by
  apply even_of_reduce_eq_zero
  have hv := congrFun hy v
  rw [famLambdaInt, sub_eq_add_neg, reduce_add, reduce_famLambda_coeff, reduce_neg4,
    reduce_laplacian4, hv, reduce_degree4]
  exact self_add_self _

omit [Fintype V] in
theorem twice_famLambda {k l : ZMod 2} {y : V → ZMod 2} (hy : IsLapSolution G l y) (v : V) :
    twice (famLambda G k l y v) = famLambdaInt G k l y v :=
  twice_half (famLambdaInt_even G hy v)

/-! ### Collecting the terms -/

theorem sum_ends4_lift (c : V → ZMod 4) :
    ∑ ed, (c (G.src ed) + c (G.dst ed)) = ∑ v, c v * degree4 G v := by
  simp only [degree4, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ed _ => (sum_mul_ends4 G c ed).symm

theorem sum_ends_bits (c : V → ZMod 2) :
    ∑ ed, (c (G.src ed) + c (G.dst ed)) = OrderEight.inner c (degParity G) := by
  simp only [OrderEight.inner, degParity, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ed _ => (sum_mul_ends G c ed).symm

/-- The terms with `h`, other than `-q(h)`: `∑_v h_v Λ(y)_v`. -/
theorem sum_hTerms (k l : ZMod 2) (h y : V → ZMod 2) :
    -pairForm G h y + (lift l + 2 * lift k) * ∑ ed, (lift (h (G.src ed)) + lift (h (G.dst ed))) +
        2 * lift l * ∑ ed, (lift (h (G.src ed)) * lift (y (G.src ed)) +
          lift (h (G.dst ed)) * lift (y (G.dst ed))) =
      ∑ v, lift (h v) * famLambdaInt G k l y v := by
  rw [pairForm_eq_sum, sum_ends4_lift G (fun v => lift (h v)),
    sum_ends4_lift G (fun v => lift (h v) * lift (y v))]
  simp only [famLambdaInt, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- The exponent of a colouring `(h, y, p)`. -/
theorem familyExponent_sum (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (h y p : V → ZMod 2) :
    ∑ ed, familyExponent e j k l (colouringBits.symm (h, y, p) (G.src ed))
        (colouringBits.symm (h, y, p) (G.dst ed)) =
      famTheta G e j y - cutForm G h + ∑ v, lift (h v) * famLambdaInt G k l y v +
        twice (OrderEight.inner p (laplacian G y) + l * OrderEight.inner p (degParity G)) := by
  rw [← sum_hTerms, inner_laplacian, cutBilinear, ← sum_ends_bits]
  simp only [famTheta, cutForm, pairForm, edgeForm, Finset.mul_sum, twice_add, twice_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ed _ => ?_
  simp only [colouringBits_symm_apply, familyExponent_bits, twice_add, mul_add]
  ring

/-- **Lemma (three bits, for the family).** On every multigraph,
`Z_N(G) = 2^n ∑_{Lap y = l o} i^(θ(y)) conj F(λ(y))`. -/
theorem partitionFunction_family_eq_solutionSum (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    partitionFunction G (familyMatrix e j k l) = (2 : GaussianRat) ^ Fintype.card V *
      ∑ y ∈ Finset.univ.filter (IsLapSolution G l),
        ipow (famTheta G e j y) * star (cutGaussSum G (famLambda G k l y)) := by
  have h1 : partitionFunction G (familyMatrix e j k l) = ∑ σ : V → Fin 8,
      ipow (∑ ed, familyExponent e j k l (σ (G.src ed)) (σ (G.dst ed))) := by
    simp only [partitionFunction, familyMatrix, ipow_sum]
  have h2 : ∀ h y p : V → ZMod 2, ipow (∑ ed, familyExponent e j k l
      (colouringBits.symm (h, y, p) (G.src ed)) (colouringBits.symm (h, y, p) (G.dst ed))) =
        ipow (famTheta G e j y - cutForm G h + ∑ v, lift (h v) * famLambdaInt G k l y v) *
          ipow (twice (OrderEight.inner p (laplacian G y + fun v => l * degParity G v))) := by
    intro h y p
    have hl : OrderEight.inner p (fun v => l * degParity G v) =
        l * OrderEight.inner p (degParity G) := by
      simp only [OrderEight.inner, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [familyExponent_sum, ← ipow_add, OrderEight.inner_add_right, hl]
  rw [h1, ← colouringBits.symm.sum_comp]
  simp only [Fintype.sum_prod_type, h2, ← Finset.mul_sum, sum_character]
  rw [show ∀ F : (V → ZMod 2) → (V → ZMod 2) → GaussianRat,
    (∑ h, ∑ y, F h y) = ∑ y, ∑ h, F h y from fun F => Finset.sum_comm]
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hz : (laplacian G y + fun v => l * degParity G v) = 0 ↔ IsLapSolution G l y := by
    constructor
    · intro h0
      funext v
      have := congrFun h0 v
      simp only [Pi.add_apply, Pi.zero_apply] at this
      exact eq_of_add_eq_zero₂ this |>.symm
    · intro hy
      rw [hy]
      funext v
      show l * degParity G v + l * degParity G v = 0
      exact self_add_self _
  by_cases hy : IsLapSolution G l y
  · rw [ite_eq_left hy, ite_eq_left (hz.mpr hy), ← Finset.sum_mul,
      mul_comm _ ((2 : GaussianRat) ^ Fintype.card V)]
    congr 1
    rw [cutGaussSum, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [star_ipow, ← ipow_add]
    congr 1
    have hl : ∑ v, lift (h v) * famLambdaInt G k l y v = twice (OrderEight.inner h (famLambda G k l y)) := by
      rw [OrderEight.inner, twice_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← twice_famLambda G hy v, lift_mul_twice]
    rw [hl, neg_add, neg_twice]
    ring
  · rw [ite_eq_right hy]
    simp only [ite_eq_right (fun h0 => hy (hz.mp h0)), mul_zero, Finset.sum_const_zero]

end Graph

end SymPlGH.Paper.OrderEightFamily
