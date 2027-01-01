module

public import SymPlGH.Paper.OrderEight.AlgebraGauss

@[expose] public section

noncomputable section

/-!
# Step 1: three bits, three roles

Write a colouring of a multigraph as three vectors of bits `(h, y, p)`, the bits `x₀, x₁, x₂`
at every vertex. The exponent of the summand is a sum over the edge occurrences of
`f(x_u) + f(x_v) + β(x_u, x_v)`; loops need no separate treatment, since the identity used
below holds edge by edge for any two endpoint colours. The bit `p` enters only through
`2 B(p, y)`, where `B(p, y) = ⟨p, L y⟩` is the cut form, so summing over `p` gives `2^n` if `y`
is harmonic and `0` otherwise. The bit `h` enters through `-q(h) - 2⟨h, ν(y)⟩`, and what is left
is `e(y) = ∑_{uv} y_u y_v`. Hence

  `Z_C(G) = 2^n ∑_{y harmonic} i^(e(y)) · conj F(ν(y))`,  `F(λ) = ∑_h i^(q(h)) (-1)^⟨h, λ⟩`.
-/

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement SymPlGH.Paper.Example
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E)

/-! ### Quantities on the vertices and the edges -/

/-- The standard pairing `⟨a, b⟩ = ∑_v a_v b_v` over `𝔽₂`. -/
def inner (a b : V → ZMod 2) : ZMod 2 := ∑ v, a v * b v

/-- The cut form `B(a, b) = ∑_e (a_u + a_v)(b_u + b_v)`, the parity of `|δa ∩ δb|`. -/
def cutBilinear (a b : V → ZMod 2) : ZMod 2 :=
  ∑ e, (a (G.src e) + a (G.dst e)) * (b (G.src e) + b (G.dst e))

/-- The size of the cut, `q(h) = |δh|`, modulo `4`. -/
def cutForm (h : V → ZMod 2) : ZMod 4 := ∑ e, lift (h (G.src e) + h (G.dst e))

/-- `∑_e (h_u + h_v)(y_u + y_v)` with the bits read as integers, modulo `4`; for harmonic `y`
it is `2 ⟨h, ν(y)⟩`. -/
def pairForm (h y : V → ZMod 2) : ZMod 4 :=
  ∑ e, (lift (h (G.src e)) + lift (h (G.dst e))) * (lift (y (G.src e)) + lift (y (G.dst e)))

/-- `e(y) = ∑_{uv ∈ E} y_u y_v + ∑_{loops at v} y_v` modulo `4`. -/
def edgeForm (y : V → ZMod 2) : ZMod 4 := ∑ e, lift (y (G.src e)) * lift (y (G.dst e))

/-- **The Gauss sum of the cut form**, `F(λ) = ∑_h i^(q(h)) (-1)^⟨h, λ⟩`. -/
def cutGaussSum (lam : V → ZMod 2) : GaussianRat :=
  ∑ h : V → ZMod 2, ipow (cutForm G h + twice (inner h lam))

/-- The number of ends of `e` at `v`, in `ℤ/4`. -/
def ends4 (e : E) (v : V) : ZMod 4 :=
  (if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0)

/-- `∑_{ends at v} (y_v + y_other)` with the bits read as integers, modulo `4`. -/
def laplacian4 (y : V → ZMod 2) (v : V) : ZMod 4 :=
  ∑ e, ends4 G e v * (lift (y (G.src e)) + lift (y (G.dst e)))

/-- **The map `ν`**: `ν(y)_v = ½ (deg(v) y_v + ∑_{u ∼ v} y_u) mod 2`; for harmonic `y` the sum
is even. -/
def halfLaplacian (y : V → ZMod 2) : V → ZMod 2 := fun v => half (laplacian4 G y v)

/-! ### Elementary identities -/

theorem lift_add (a b : ZMod 2) : lift (a + b) = lift a + lift b - 2 * lift a * lift b := by
  revert a b; decide

theorem twice_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    twice (∑ i ∈ s, f i) = ∑ i ∈ s, twice (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, twice_add, ih]

theorem ipow_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 4) :
    ipow (∑ i ∈ s, f i) = ∏ i ∈ s, ipow (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ipow_add, ih]

theorem star_ipow (k : ZMod 4) : star (ipow k) = ipow (-k) := (ipow_neg k).symm

omit [Fintype E] in
theorem sum_mul_ends (c : V → ZMod 2) (e : E) :
    ∑ v, c v * ends G e v = c (G.src e) + c (G.dst e) := by
  simp [ends, mul_add, Finset.sum_add_distrib]

omit [Fintype E] in
theorem sum_mul_ends4 (c : V → ZMod 4) (e : E) :
    ∑ v, c v * ends4 G e v = c (G.src e) + c (G.dst e) := by
  simp [ends4, mul_add, Finset.sum_add_distrib]

/-- `⟨c, L y⟩ = B(c, y)`. -/
theorem inner_laplacian (c y : V → ZMod 2) : inner c (laplacian G y) = cutBilinear G c y := by
  simp only [inner, laplacian, Finset.mul_sum, cutBilinear]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← sum_mul_ends G c e, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

omit [Fintype V] [DecidableEq V] in
theorem cutBilinear_comm (a b : V → ZMod 2) : cutBilinear G a b = cutBilinear G b a := by
  simp only [cutBilinear, mul_comm]

omit [Fintype V] [DecidableEq V] in
theorem cutBilinear_add_left (a a' b : V → ZMod 2) :
    cutBilinear G (a + a') b = cutBilinear G a b + cutBilinear G a' b := by
  simp only [cutBilinear, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem inner_single (v : V) (w : V → ZMod 2) : inner (Pi.single v 1) w = w v := by
  simp [inner, Pi.single_apply]

omit [DecidableEq V] in
theorem inner_comm (a b : V → ZMod 2) : inner a b = inner b a := by
  simp only [inner, mul_comm]

omit [DecidableEq V] in
theorem inner_add_left (a a' b : V → ZMod 2) : inner (a + a') b = inner a b + inner a' b := by
  simp only [inner, Pi.add_apply, add_mul, Finset.sum_add_distrib]

omit [DecidableEq V] in
theorem inner_add_right (a b b' : V → ZMod 2) : inner a (b + b') = inner a b + inner a b' := by
  simp only [inner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq V] in
theorem inner_zero_right (a : V → ZMod 2) : inner a 0 = 0 := by simp [inner]

/-- A vector is harmonic exactly when its cut form with every vector vanishes. -/
theorem isHarmonic_iff (y : V → ZMod 2) :
    IsHarmonic G y ↔ ∀ c, cutBilinear G c y = 0 := by
  constructor
  · intro hy c
    rw [← inner_laplacian, show laplacian G y = 0 from hy, inner_zero_right]
  · intro h
    funext v
    rw [← inner_single v (laplacian G y), inner_laplacian, h]
    rfl

omit [Fintype V] in
/-- The Laplacian is additive. -/
theorem laplacian_add (a b : V → ZMod 2) : laplacian G (a + b) = laplacian G a + laplacian G b := by
  funext v
  simp only [laplacian, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- The Laplacian as a linear map. -/
def laplacianMap : (V → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := laplacian G
      map_zero' := by funext v; simp [laplacian]
      map_add' := laplacian_add G }

omit [Fintype V] in
@[simp] theorem laplacianMap_apply (y : V → ZMod 2) : laplacianMap G y = laplacian G y := rfl

/-- The harmonic vectors, as a subspace. -/
def harmonic : Submodule (ZMod 2) (V → ZMod 2) := LinearMap.ker (laplacianMap G)

omit [Fintype V] in
theorem mem_harmonic (y : V → ZMod 2) : y ∈ harmonic G ↔ IsHarmonic G y := Iff.rfl

/-! ### `ν` and the pairing with it -/

/-- Reduction `ℤ/4 → 𝔽₂`. -/
def reduce (k : ZMod 4) : ZMod 2 := (k.val : ZMod 2)

theorem reduce_add (k l : ZMod 4) : reduce (k + l) = reduce k + reduce l := by
  revert k l; decide

theorem reduce_mul (k l : ZMod 4) : reduce (k * l) = reduce k * reduce l := by
  revert k l; decide

theorem reduce_lift (a : ZMod 2) : reduce (lift a) = a := by revert a; decide

theorem reduce_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 4) :
    reduce (∑ i ∈ s, f i) = ∑ i ∈ s, reduce (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reduce_add, ih]

omit [Fintype V] in
theorem reduce_laplacian4 (y : V → ZMod 2) (v : V) :
    reduce (laplacian4 G y v) = laplacian G y v := by
  simp only [laplacian4, laplacian, reduce_sum, reduce_mul, reduce_add, reduce_lift, ends4, ends]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  congr 1 <;> split_ifs <;> decide

omit [Fintype V] in
theorem laplacian4_even {y : V → ZMod 2} (hy : IsHarmonic G y) (v : V) :
    laplacian4 G y v + laplacian4 G y v = 0 := by
  have h : reduce (laplacian4 G y v) = 0 := by
    rw [reduce_laplacian4]; exact congrFun hy v
  revert h; generalize laplacian4 G y v = k; revert k; decide

omit [Fintype V] in
theorem twice_halfLaplacian {y : V → ZMod 2} (hy : IsHarmonic G y) (v : V) :
    twice (halfLaplacian G y v) = laplacian4 G y v :=
  twice_half (laplacian4_even G hy v)

theorem pairForm_eq_sum (h y : V → ZMod 2) :
    pairForm G h y = ∑ v, lift (h v) * laplacian4 G y v := by
  simp only [laplacian4, Finset.mul_sum, pairForm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← sum_mul_ends4 G (fun v => lift (h v)) e, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

theorem lift_mul_twice (a b : ZMod 2) : lift a * twice b = twice (a * b) := by
  revert a b; decide

/-- For harmonic `y`, `∑_e (h_u + h_v)(y_u + y_v) = 2 ⟨h, ν(y)⟩` modulo `4`. -/
theorem pairForm_eq_twice_inner (h : V → ZMod 2) {y : V → ZMod 2} (hy : IsHarmonic G y) :
    pairForm G h y = twice (inner h (halfLaplacian G y)) := by
  rw [pairForm_eq_sum, inner, twice_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← twice_halfLaplacian G hy v, lift_mul_twice]

/-! ### Characters of `𝔽₂^V` -/

theorem sum_bit_ipow (w : ZMod 2) :
    ∑ b : ZMod 2, ipow (twice (b * w)) = if w = 0 then 2 else 0 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  fin_cases w
  · show ipow (twice (0 * 0)) + ipow (twice (1 * 0)) = if (0 : ZMod 2) = 0 then 2 else 0
    rw [mul_zero, mul_zero, twice_zero, ipow_zero, ite_eq_left rfl]; norm_num
  · show ipow (twice (0 * 1)) + ipow (twice (1 * 1)) = if (1 : ZMod 2) = 0 then 2 else 0
    rw [zero_mul, one_mul, twice_zero, ipow_zero, show twice 1 = 2 from rfl, ipow_two,
      ite_eq_right (by decide)]
    norm_num

/-- **Orthogonality of characters**: `∑_p (-1)^⟨p, w⟩ = 2^n [w = 0]`. -/
theorem sum_character (w : V → ZMod 2) :
    ∑ p : V → ZMod 2, ipow (twice (inner p w)) =
      if w = 0 then (2 : GaussianRat) ^ Fintype.card V else 0 := by
  have h1 : ∀ p : V → ZMod 2, ipow (twice (inner p w)) = ∏ v, ipow (twice (p v * w v)) := by
    intro p
    rw [inner, twice_sum, ipow_sum]
  simp only [h1]
  rw [← Fintype.prod_sum (fun v (b : ZMod 2) => ipow (twice (b * w v)))]
  simp only [sum_bit_ipow]
  split_ifs with hw
  · subst hw; simp
  · obtain ⟨v, hv⟩ : ∃ v, w v ≠ 0 := by
      by_contra h; push Not at h; exact hw (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

/-! ### Step 1 -/

/-- The colourings of `V` as three vectors of bits. -/
def colouringBits : (V → Fin 8) ≃ (V → ZMod 2) × (V → ZMod 2) × (V → ZMod 2) where
  toFun σ := (fun v => (bits (σ v)).1, fun v => (bits (σ v)).2.1, fun v => (bits (σ v)).2.2)
  invFun t v := bits.symm (t.1 v, t.2.1 v, t.2.2 v)
  left_inv σ := by funext v; simp
  right_inv t := by simp

omit [Fintype V] [DecidableEq V] in
theorem colouringBits_symm_apply (h y p : V → ZMod 2) (v : V) :
    (colouringBits.symm (h, y, p)) v = bits.symm (h v, y v, p v) := rfl

/-- The exponent of one edge, by the three roles of the bits. -/
theorem exponent_bits (a₀ a₁ a₂ b₀ b₁ b₂ : ZMod 2) :
    exponent (bits.symm (a₀, a₁, a₂)) (bits.symm (b₀, b₁, b₂)) =
      -lift (a₀ + b₀) - (lift a₀ + lift b₀) * (lift a₁ + lift b₁) + lift a₁ * lift b₁ +
        twice ((a₂ + b₂) * (a₁ + b₁)) := by
  revert a₀ a₁ a₂ b₀ b₁ b₂; decide

theorem exponent_sum (h y p : V → ZMod 2) :
    ∑ e, exponent (colouringBits.symm (h, y, p) (G.src e))
        (colouringBits.symm (h, y, p) (G.dst e)) =
      -cutForm G h - pairForm G h y + edgeForm G y + twice (inner p (laplacian G y)) := by
  rw [inner_laplacian, cutBilinear, twice_sum, cutForm, pairForm, edgeForm]
  simp only [colouringBits_symm_apply, exponent_bits, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]

/-- **Lemma (three bits, three roles).** On every multigraph,
`Z_C(G) = 2^n ∑_{y harmonic} i^(e(y)) · conj F(ν(y))`. -/
theorem partitionFunction_eq_harmonicSum :
    partitionFunction G orderEight = (2 : GaussianRat) ^ Fintype.card V *
      ∑ y ∈ Finset.univ.filter (IsHarmonic G),
        ipow (edgeForm G y) * star (cutGaussSum G (halfLaplacian G y)) := by
  have h1 : partitionFunction G orderEight = ∑ σ : V → Fin 8,
      ipow (∑ e, exponent (σ (G.src e)) (σ (G.dst e))) := by
    simp only [partitionFunction, orderEight, ipow_sum]
  have h2 : ∀ h y p : V → ZMod 2, ipow (∑ e, exponent (colouringBits.symm (h, y, p) (G.src e))
      (colouringBits.symm (h, y, p) (G.dst e))) =
        ipow (edgeForm G y - cutForm G h - pairForm G h y) *
          ipow (twice (inner p (laplacian G y))) := by
    intro h y p
    rw [exponent_sum, ← ipow_add]
    congr 1
    ring
  rw [h1, ← colouringBits.symm.sum_comp]
  simp only [Fintype.sum_prod_type, h2, ← Finset.mul_sum, sum_character]
  rw [show ∀ F : (V → ZMod 2) → (V → ZMod 2) → GaussianRat,
    (∑ h, ∑ y, F h y) = ∑ y, ∑ h, F h y from fun F => Finset.sum_comm]
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : IsHarmonic G y
  · rw [ite_eq_left hy, ite_eq_left (show laplacian G y = 0 from hy), ← Finset.sum_mul,
      mul_comm _ ((2 : GaussianRat) ^ Fintype.card V)]
    congr 1
    rw [cutGaussSum, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [star_ipow, ← ipow_add, pairForm_eq_twice_inner G h hy]
    congr 1
    ring
  · rw [ite_eq_right hy]
    simp only [ite_eq_right (show ¬ laplacian G y = 0 from hy), mul_zero, Finset.sum_const_zero]

end SymPlGH.Paper.OrderEight
