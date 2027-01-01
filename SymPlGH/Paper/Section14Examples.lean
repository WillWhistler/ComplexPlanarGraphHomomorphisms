module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Basis
public import SymPlGH.Paper.Section14MovingNames

/-!
# The two worked examples of Section 14

Exact checks of the numbers that Section 14 prints for its two examples, by computation in the Gaussian integers and
in `ZMod 4`.

**The smallest instance with a table**: `C = (i^{xy})` on `ℤ/4` with the weights `i^{x²}`, `i^{y²}`, on two vertices
joined by two edges.

* `smallest_value`: the value `Σ_{x,y} i^{x²+y²} (-1)^{xy} = 8 + 8i`;
* `smallest_tree_y`, `smallest_tree_x`: the contributions of the closed tree of `y` over a square class `J`
  (`2` for `{0,2}`, `2i` for `{1,3}`) and of the box `B_f` with the closed tree of `x` (`2 + 2i` at the number `1`,
  `2 - 2i` at the number `2`);
* `smallest_entries`: the two nonzero entries `F = 2 (2 + 2i) = 4 + 4i` and `F = 2i (2 - 2i) = 4 + 4i`, their quotient
  `1`, `S = 2`, and `F(z₀) S = 8 + 8i`, the value; `smallest_value_eq_entries`: the value is the sum of the two
  entries;
* the matrices `V_y` of the weight of `y`, written `T = W₀/2` and `T' = W₁/2`: `W₀ᴴ W₀ = 4` and `W₁ᴴ W₁ = 4`
  (`smallest_unitary`), `T' = i T X²` (`smallest_V_shift`), `T` and `T'` linearly independent
  (`smallest_V_independent`), so that they span a space of dimension two, `T · span{I, X²}`;
* `smallest_channel`: `(1/16) Σ_{y,y'} V_y^* V_{y'} Y V_{y'}^* V_y = E₀ Y E₀ + E₁ Y E₁` for every matrix `Y`, with
  `E₀ = (I + X²)/2`, `E₁ = (I - X²)/2` (written with `V_y = W_{y mod 2}/2` and cleared of denominators), and
  `smallest_E`: `E₀`, `E₁` are orthogonal idempotents with `E₀ + E₁ = I`, `E₀ - E₁ = X²`.

**A leaf with two lists** (the Fourier matrix `F₈` with twins `±1`): a label `K ∈ ℤ/4` led round the twisted leaf is
reflected at the square class `J`, `K ↦ 2J - K`, and kept or displaced by `2`.

* `leaf_returns`: for every `J` and both displacements the label returns as `r₀(K) = -K` or `r₁(K) = 2 - K`, and both
  occur;
* `leaf_pair`: the pair `(0, 1)` returns as `(0, 3)` or `(2, 1)`, never as `(0, 1)` or `(2, 3)`;
* `leaf_lists_disagree`: `r₀` and `r₁` agree at no number;
* `leaf_M5`: the same conclusion through (M5) (`MovingNames.movingNames_M5`): the graph of the two lists on `ℤ/4` is
  preserved by the Mal'tsev operation `x - y + z`, so two of the lists that agree at one number agree everywhere,
  and `r₀ ≠ r₁` at `0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Examples14

open Matrix

/-- The imaginary unit of the Gaussian integers. -/
local notation "ι" => (⟨0, 1⟩ : GaussianInt)

/-! ## The smallest instance with a table -/

/-- **The value of the smallest instance**: `Σ_{x,y ∈ ℤ/4} i^{x²+y²} (-1)^{xy} = 8 + 8i`. -/
theorem smallest_value :
    ∑ x : Fin 4, ∑ y : Fin 4, ι ^ (x.val ^ 2 + y.val ^ 2) * (-1) ^ (x.val * y.val) = ⟨8, 8⟩ := by
  decide

/-- **The closed tree of `y` over a square class**: `Σ_{y ∈ {0,2}} i^{y²} = 2` and `Σ_{y ∈ {1,3}} i^{y²} = 2i`. -/
theorem smallest_tree_y : ι ^ (0 ^ 2) + ι ^ (2 ^ 2) = 2 ∧ ι ^ (1 ^ 2) + ι ^ (3 ^ 2) = ⟨0, 2⟩ := by
  decide

/-- **The box `B_f` with the closed tree of `x`**: `Σ_x i^{x²} = 2 + 2i` (the number `1`, square class `{0,2}` of
`y`) and `Σ_x i^{x²} (-1)^x = 2 - 2i` (the number `2`, square class `{1,3}`). -/
theorem smallest_tree_x :
    ∑ x : Fin 4, ι ^ (x.val ^ 2) = ⟨2, 2⟩ ∧ ∑ x : Fin 4, ι ^ (x.val ^ 2) * (-1) ^ x.val = ⟨2, -2⟩ := by
  decide

/-- **The two nonzero entries of the table**, their quotient, `S` and the value returned:
`F(z₀) = 2 (2 + 2i) = 4 + 4i`, `F(z₁) = 2i (2 - 2i) = 4 + 4i`, `F(z₁) = 1 · F(z₀)`, `S = 1 + 1 = 2` and
`F(z₀) S = 8 + 8i`. -/
theorem smallest_entries :
    (2 : GaussianInt) * ⟨2, 2⟩ = ⟨4, 4⟩ ∧ (⟨0, 2⟩ : GaussianInt) * ⟨2, -2⟩ = ⟨4, 4⟩ ∧
      (⟨4, 4⟩ : GaussianInt) = 1 * ⟨4, 4⟩ ∧ (1 + 1 : GaussianInt) = 2 ∧ (⟨4, 4⟩ : GaussianInt) * 2 = ⟨8, 8⟩ := by
  decide

/-- **The value is the sum of the two entries**: the sum over `y` splits by the square class of `y`, the factor
`(-1)^{xy}` depending on that class only. -/
theorem smallest_value_eq_entries :
    ∑ x : Fin 4, ∑ y : Fin 4, ι ^ (x.val ^ 2 + y.val ^ 2) * (-1) ^ (x.val * y.val) =
      (ι ^ (0 ^ 2) + ι ^ (2 ^ 2)) * ∑ x : Fin 4, ι ^ (x.val ^ 2) +
        (ι ^ (1 ^ 2) + ι ^ (3 ^ 2)) * ∑ x : Fin 4, ι ^ (x.val ^ 2) * (-1) ^ x.val := by
  decide

/-- `2T`, for the matrix `T = V₀ = V₂` of the weight of `y`. -/
def W₀ : Matrix (Fin 4) (Fin 4) GaussianInt :=
  !![⟨1, 1⟩, 0, ⟨1, -1⟩, 0; 0, ⟨1, -1⟩, 0, ⟨1, 1⟩; ⟨1, -1⟩, 0, ⟨1, 1⟩, 0; 0, ⟨1, 1⟩, 0, ⟨1, -1⟩]

/-- `2T'`, for the matrix `T' = V₁ = V₃` of the weight of `y`. -/
def W₁ : Matrix (Fin 4) (Fin 4) GaussianInt :=
  !![⟨1, 1⟩, 0, ⟨-1, 1⟩, 0; 0, ⟨-1, 1⟩, 0, ⟨1, 1⟩; ⟨-1, 1⟩, 0, ⟨1, 1⟩, 0; 0, ⟨1, 1⟩, 0, ⟨-1, 1⟩]

/-- The square `X²` of the cyclic shift of `ℤ/4`. -/
def X₂ : Matrix (Fin 4) (Fin 4) GaussianInt := fun i j => if j.val = (i.val + 2) % 4 then 1 else 0

/-- **The matrices of the weight are unitary**: `(2T)ᴴ (2T) = 4` and `(2T')ᴴ (2T') = 4`. -/
theorem smallest_unitary : W₀ᴴ * W₀ = 4 ∧ W₁ᴴ * W₁ = 4 := by
  decide

/-- **`T' = i T X²`**: the second matrix of the weight is the first times the square of the shift. -/
theorem smallest_V_shift : W₁ = ι • (W₀ * X₂) := by
  decide

/-- **The two matrices of the weight are linearly independent**, so the matrices `V_y` span a space of dimension
two, `T · span{I, X²}`. -/
theorem smallest_V_independent (a b : GaussianInt) (h : a • W₀ + b • W₁ = 0) : a = 0 ∧ b = 0 := by
  have h00 := congrFun (congrFun h 0) 0
  have h02 := congrFun (congrFun h 0) 2
  simp [W₀, W₁] at h00 h02
  have e1 : (a + b) * ⟨1, 1⟩ = 0 := by rw [add_mul]; exact h00
  have e2 : (a - b) * ⟨1, -1⟩ = 0 := by
    rw [sub_mul]
    have : b * (⟨-1, 1⟩ : GaussianInt) = -(b * ⟨1, -1⟩) := by rw [← mul_neg]; rfl
    rw [this] at h02
    rw [sub_eq_add_neg]; exact h02
  have n1 : (⟨1, 1⟩ : GaussianInt) ≠ 0 := by decide
  have n2 : (⟨1, -1⟩ : GaussianInt) ≠ 0 := by decide
  have s1 := (mul_eq_zero.mp e1).resolve_right n1
  have s2 := (mul_eq_zero.mp e2).resolve_right n2
  have hab : a = b := sub_eq_zero.mp s2
  subst hab
  have h2 : (2 : GaussianInt) * a = 0 := by rw [two_mul]; exact s1
  have : a = 0 := (mul_eq_zero.mp h2).resolve_left (by decide)
  exact ⟨this, this⟩

/-- `2E₀ = I + X²` and `2E₁ = I - X²`: `E₀`, `E₁` are orthogonal idempotents with `E₀ + E₁ = I` and
`E₀ - E₁ = X²`. -/
theorem smallest_E :
    (1 + X₂) * (1 + X₂) = 2 • (1 + X₂) ∧ (1 - X₂) * (1 - X₂) = 2 • (1 - X₂) ∧ (1 + X₂) * (1 - X₂) = 0 ∧
      (1 + X₂) + (1 - X₂) = (2 : Matrix (Fin 4) (Fin 4) GaussianInt) ∧ (1 + X₂) - (1 - X₂) = 2 • X₂ := by
  decide

/-- A sum of products `A Y B` over a list of pairs `(A, B)`. -/
def sandwichSum (l : List (Matrix (Fin 4) (Fin 4) GaussianInt × Matrix (Fin 4) (Fin 4) GaussianInt))
    (Y : Matrix (Fin 4) (Fin 4) GaussianInt) : Matrix (Fin 4) (Fin 4) GaussianInt :=
  (l.map fun p => p.1 * Y * p.2).sum

/-- The left side of the channel identity, cleared of denominators: `Σ_{p,p'} W_pᴴ W_{p'} Y W_{p'}ᴴ W_p` over the
parities `p, p'` of `y, y'`. -/
def channelL : Matrix (Fin 4) (Fin 4) GaussianInt → Matrix (Fin 4) (Fin 4) GaussianInt :=
  sandwichSum [(W₀ᴴ * W₀, W₀ᴴ * W₀), (W₀ᴴ * W₁, W₁ᴴ * W₀), (W₁ᴴ * W₀, W₀ᴴ * W₁), (W₁ᴴ * W₁, W₁ᴴ * W₁)]

/-- The right side of the channel identity, cleared of denominators: `16 ((I+X²) Y (I+X²) + (I-X²) Y (I-X²))`. -/
def channelR : Matrix (Fin 4) (Fin 4) GaussianInt → Matrix (Fin 4) (Fin 4) GaussianInt :=
  sandwichSum [(16 • (1 + X₂), 1 + X₂), (16 • (1 - X₂), 1 - X₂)]

/-- A product `A Y B` is the sum of the products at the matrix units, weighted by the entries of `Y`. -/
theorem sandwich_expand (A B Y : Matrix (Fin 4) (Fin 4) GaussianInt) :
    A * Y * B = ∑ a : Fin 4, ∑ b : Fin 4, Y a b • (A * single a b 1 * B) := by
  conv_lhs => rw [matrix_eq_sum_single Y]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show single a b (Y a b) = Y a b • single a b 1 by rw [Matrix.smul_single, smul_eq_mul, mul_one],
    Matrix.mul_smul, Matrix.smul_mul]

/-- A sum of products is the sum of its values at the matrix units, weighted by the entries. -/
theorem sandwichSum_expand (l : List (Matrix (Fin 4) (Fin 4) GaussianInt × Matrix (Fin 4) (Fin 4) GaussianInt))
    (Y : Matrix (Fin 4) (Fin 4) GaussianInt) :
    sandwichSum l Y = ∑ a : Fin 4, ∑ b : Fin 4, Y a b • sandwichSum l (single a b 1) := by
  induction l with
  | nil => simp [sandwichSum]
  | cons p l ih =>
    simp only [sandwichSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, sandwich_expand p.1 p.2 Y, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_add]

/-- The channel identity at the matrix units. -/
theorem channel_single : ∀ a b : Fin 4, channelL (single a b 1) = channelR (single a b 1) := by
  decide +kernel

/-- **The channel of the weight of `y` and the expectation on `span{I, X²}`** (the paragraph "The algebras of the
sides"): `(1/16) Σ_{y,y'} V_y^* V_{y'} Y V_{y'}^* V_y = E₀ Y E₀ + E₁ Y E₁` for every matrix `Y`, written with
`V_y = W_{y mod 2}/2`, `E₀ = (I+X²)/2`, `E₁ = (I-X²)/2` and cleared of denominators (each pair of parities stands
for four pairs of colours). -/
theorem smallest_channel (Y : Matrix (Fin 4) (Fin 4) GaussianInt) : channelL Y = channelR Y := by
  rw [channelL, channelR, sandwichSum_expand, sandwichSum_expand (l := [(16 • (1 + X₂), 1 + X₂), _])]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have := channel_single a b
  rw [channelL, channelR] at this
  rw [this]

/-! ## A leaf with two lists -/

/-- The first list: `r₀(K) = -K`. -/
def r₀ (K : ZMod 4) : ZMod 4 := -K

/-- The second list: `r₁(K) = 2 - K`. -/
def r₁ (K : ZMod 4) : ZMod 4 := 2 - K

/-- **A label led round the twisted leaf returns under one of the two reflections**: reflected at the square class
`J` (`K ↦ 2J - K`) and kept or displaced by `2`, a label `K` returns as `r₀(K)` or `r₁(K)`, for every class and both
displacements, and both reflections occur. -/
theorem leaf_returns :
    (∀ J δ : ZMod 4, (δ = 0 ∨ δ = 2) →
      (fun K => 2 * J - K + δ) = r₀ ∨ (fun K => 2 * J - K + δ) = r₁) ∧
    (∃ J δ : ZMod 4, (δ = 0 ∨ δ = 2) ∧ (fun K => 2 * J - K + δ) = r₀) ∧
    (∃ J δ : ZMod 4, (δ = 0 ∨ δ = 2) ∧ (fun K => 2 * J - K + δ) = r₁) := by
  refine ⟨fun J δ hδ => ?_, ⟨0, 0, Or.inl rfl, ?_⟩, ⟨0, 2, Or.inr rfl, ?_⟩⟩
  · have key : ∀ J δ : ZMod 4, (δ = 0 ∨ δ = 2) →
        (∀ K, 2 * J - K + δ = r₀ K) ∨ (∀ K, 2 * J - K + δ = r₁ K) := by decide
    rcases key J δ hδ with h | h
    · exact Or.inl (funext h)
    · exact Or.inr (funext h)
  · funext K; simp [r₀]
  · funext K; simp only [r₁]; ring

/-- **Two labels led round together**: the pair `(0, 1)` returns as `(0, 3)` or as `(2, 1)`, never as `(0, 1)` or as
`(2, 3)`, which the two translations `K ↦ K`, `K ↦ K + 2` would give. -/
theorem leaf_pair :
    (r₀ 0, r₀ 1) = (0, 3) ∧ (r₁ 0, r₁ 1) = (2, 1) ∧
      ∀ r ∈ ({r₀, r₁} : Set (ZMod 4 → ZMod 4)), (r 0, r 1) ≠ (0, 1) ∧ (r 0, r 1) ≠ (2, 3) := by
  refine ⟨by decide, by decide, fun r hr => ?_⟩
  rcases hr with rfl | rfl
  · decide
  · decide

/-- **The two lists agree at no number.** -/
theorem leaf_lists_disagree : ∀ K : ZMod 4, r₀ K ≠ r₁ K := by
  decide

/-- The list `K ↦ c - K` as a permutation of `ℤ/4`. -/
def refl (c : ZMod 4) : Equiv.Perm (ZMod 4) where
  toFun K := c - K
  invFun K := c - K
  left_inv K := by simp
  right_inv K := by simp

/-- The lists `K ↦ c - K` written as the tuples of their values. -/
def reflTuple (c : ZMod 4) : Fin 1 → ZMod 4 := fun _ => c

/-- The Mal'tsev operation `x - y + z` of `ℤ/4`. -/
def malOp (x y z : ZMod 4) : ZMod 4 := x - y + z

theorem malOp_malTsev : SymPlGH.IsMalTsev malOp :=
  ⟨fun x y => by simp [malOp], fun x y => by simp [malOp]⟩

/-- **The graph of the two lists is preserved by `x - y + z`**: the lists `c - K` with `c ∈ {0, 2}`, on the numbers
of `ℤ/4`. -/
theorem leaf_graph_preserved :
    SymPlGH.PreservesRelation malOp
      (MovingNames.graphRel reflTuple id refl {c | c = 0 ∨ c = 2} Set.univ) := by
  rintro u₁ u₂ u₃ ⟨c₁, h₁, x₁, -, rfl⟩ ⟨c₂, h₂, x₂, -, rfl⟩ ⟨c₃, h₃, x₃, -, rfl⟩
  refine ⟨c₁ - c₂ + c₃, ?_, x₁ - x₂ + x₃, Set.mem_univ _, ?_⟩
  · have key : ∀ c₁ c₂ c₃ : ZMod 4, (c₁ = 0 ∨ c₁ = 2) → (c₂ = 0 ∨ c₂ = 2) → (c₃ = 0 ∨ c₃ = 2) →
        (c₁ - c₂ + c₃ = 0 ∨ c₁ - c₂ + c₃ = 2) := by decide
    exact key c₁ c₂ c₃ h₁ h₂ h₃
  · funext p
    fin_cases p
    · rfl
    · rfl
    · show c₁ - x₁ - (c₂ - x₂) + (c₃ - x₃) = c₁ - c₂ + c₃ - (x₁ - x₂ + x₃)
      ring

/-- **The two lists agree at no number, through (M5)**: the graph of the lists `r₀ = refl 0`, `r₁ = refl 2` being
preserved by a Mal'tsev operation, two of them that agreed at one number would agree at every number; they differ at
`0`. -/
theorem leaf_M5 (K : ZMod 4) : refl 0 K ≠ refl 2 K := by
  intro h
  have hB : Function.Injective reflTuple := fun c c' e => congrFun e 0
  have all := MovingNames.movingNames_M5 malOp_malTsev hB Function.injective_id leaf_graph_preserved
    (Or.inl rfl : (0 : ZMod 4) = 0 ∨ (0 : ZMod 4) = 2) (Or.inr rfl : (2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 2)
    (Set.mem_univ K) h (Set.mem_univ 0)
  exact absurd all (by decide)

end SymPlGH.Paper.Examples14
