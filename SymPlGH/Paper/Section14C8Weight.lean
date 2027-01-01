module

public import SymPlGH.Paper.Section14SmallestGadgetPhases
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Basis

/-!
# The matrix `C₈` on two parallel edges: the matrix, the squares and the weight

Section 14, the worked instance "The matrix `C₈` on two parallel edges": the bipartite form of the twinned matrix of
order eight, of period `4`, on two vertices `x`, `y` joined by two edges, with the weight `1` at the even degree
classes. All numbers are exact, in the Gaussian integers; a matrix with a denominator is written cleared of it.

* `c8_eq_orderEight`, `c8_eq_printed`: the entries `C₈(x, x') = i^{f(x)+f(x')+β(x,x')}` (`OrderEight.orderEight`), as
  printed;
* `c8_value`: `Z = Σ_{x,y} C₈(x,y)² = 32`;
* the squares: `C₈^{∘2}` has the entries `±1` (`c8_sq_pm_one`), it is `Λ(x mod 4, y mod 4)` for the printed
  Hadamard matrix `Λ` of order `4` (`c8_sq_eq_classMatrix`, `classMatrix_hadamard`), its square classes are the pairs
  `{J, J+4}` of colours that differ in the bit `x₂` (`c8_squareClass_iff`), and `λ_{fc} = ½ C₈(f,c)²` in the form
  `Σ_{y ∈ {c, c+4}} C₈(f,y)² = 2 C₈(f,c)²` (`c8_lambda`);
* the matrix `T = ⅛ conj(C₈ C₈ᵀ)` of the weight, written `8T = T8`: its entry at `(x, z)` is one of `±4, ±4i` if
  `x₁ = z₁` and `0` otherwise (`T8_entries`);
* the matrices `V_y(x,z) = T(x,z) conj(C₈(x,y))³ C₈(z,y)`, written `8V_y = Vw y`: unitary and fixing `1`
  (`Vw_unitary`, `Vw_mulVec_one`), `V_y = V_{y+4}` and the four classes `{y, y+4}` (`Vw_add_four`, `Vw_eq_iff`),
  `V₀` as printed in the order `0,1,4,5,2,3,6,7` of the colours (`Vw_zero_printed`), and no `V_y` is a permutation
  matrix (`Vw_not_permutation`);
* the bit `x₂` of a colour enters `C₈` through the sign `(-1)^{x₂(x₁+x'₁)}` alone (`c8_bit_two`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.ExamplesC8

open Matrix SymPlGH.Paper.OrderEight SymPlGH.Paper.Examples14

/-! ## The matrix -/

/-- The matrix of order eight in the Gaussian integers: `C₈(x, x') = i^{f(x)+f(x')+β(x,x')}`. -/
def c8 (a b : Fin 8) : GaussianInt := ipZ (exponent a b)

/-- The entries are those of `OrderEight.orderEight`, read in `ℚ(i)`. -/
theorem c8_eq_orderEight (a b : Fin 8) : gaussIntToRat (c8 a b) = orderEight a b :=
  gaussIntToRat_ipZ _

/-- The matrix `C₈` as printed, the colours `x = (x₀,x₁,x₂)` numbered `x₀ + 2x₁ + 4x₂`. -/
def c8Printed : Matrix (Fin 8) (Fin 8) GaussianInt :=
  !![⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩;
    ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩;
    ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩;
    ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩;
    ⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 0⟩;
    ⟨0, -1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩;
    ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩;
    ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩]

/-- **`C₈` as printed.** -/
theorem c8_eq_printed : Matrix.of c8 = c8Printed := by
  decide +kernel

theorem c8_symm : ∀ a b : Fin 8, c8 a b = c8 b a := by
  decide +kernel

/-- **The value of the instance**: `Z_W(G, w) = Σ_{x,y} C₈(x,y)² = 32`. -/
theorem c8_value : ∑ x : Fin 8, ∑ y : Fin 8, c8 x y ^ 2 = 32 := by
  decide +kernel

/-! ## The squares -/

/-- The bit `x₁` of a colour. -/
def bit1 (x : Fin 8) : ℕ := x.val / 2 % 2

/-- The bit `x₂` of a colour. -/
def bit2 (x : Fin 8) : ℕ := x.val / 4 % 2

/-- The square class `x mod 4` of a colour: the colour with the bit `x₂` removed. -/
def sqClass (x : Fin 8) : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The Hadamard matrix `Λ` of order `4` of the square classes. -/
def classMatrix : Matrix (Fin 4) (Fin 4) GaussianInt :=
  !![1, -1, 1, 1; -1, 1, 1, 1; 1, 1, -1, 1; 1, 1, 1, -1]

/-- **The entries of `C₈^{∘2}` are `±1`.** -/
theorem c8_sq_pm_one : ∀ x y : Fin 8, c8 x y ^ 2 = 1 ∨ c8 x y ^ 2 = -1 := by
  decide +kernel

/-- **`C₈(x,y)² = Λ(ι(x), ȷ(y))`** with `ι = ȷ` the square class `x mod 4` and `α = β = 1`. -/
theorem c8_sq_eq_classMatrix : ∀ x y : Fin 8, c8 x y ^ 2 = classMatrix (sqClass x) (sqClass y) := by
  decide +kernel

/-- **`Λ` is a Hadamard matrix of order `4`**: `Λ Λᵀ = 4`, `Λ` being real and symmetric. -/
theorem classMatrix_hadamard : classMatrix * classMatrixᵀ = 4 ∧ classMatrixᵀ = classMatrix := by
  decide +kernel

/-- **The square classes are the pairs `{J, J + 4}`**, the colours that differ in the bit `x₂`: two rows of
`C₈^{∘2}` are equal exactly when their colours agree up to the bit `x₂`, and otherwise they are orthogonal. The same
holds for the columns, `C₈` being symmetric. -/
theorem c8_squareClass_iff : ∀ x x' : Fin 8,
    ((∀ y : Fin 8, c8 x y ^ 2 = c8 x' y ^ 2) ↔ x' = x ∨ x' = x + 4) ∧
      (sqClass x ≠ sqClass x' → ∑ y : Fin 8, c8 x y ^ 2 * c8 x' y ^ 2 = 0) := by
  decide +kernel

/-- **The numbers `λ_{fc}`**: `λ_{fc} = ⟨q_c, p_f⟩ = ½ C₈(f,c)²`, with `p_f = 8^{-1/2}(C₈(f,y)²)_y` and `q_c` the
normalized indicator of the square class of `c`; that is, `Σ_{y ∈ {c, c+4}} C₈(f,y)² = 2 C₈(f,c)²`. -/
theorem c8_lambda : ∀ f c : Fin 8, c8 f c ^ 2 + c8 f (c + 4) ^ 2 = 2 * c8 f c ^ 2 := by
  decide +kernel

/-- **The bit `x₂` enters only through a sign**: `C₈(x,x') = C₈(x mod 4, x' mod 4) · (-1)^{x₂(x₁+x'₁) + x'₂(x₁+x'₁)}`,
the colours with their bits `x₂` removed; at a vertex of even degree the signs `(-1)^{x₂ x₁}` of its own bit
cancel. -/
theorem c8_bit_two : ∀ x x' : Fin 8,
    c8 x x' = c8 (Fin.castLE (by norm_num) (sqClass x)) (Fin.castLE (by norm_num) (sqClass x')) *
      (-1) ^ ((bit2 x + bit2 x') * (bit1 x + bit1 x')) := by
  decide +kernel

/-! ## The weight -/

/-- `8T = conj(C₈ C₈ᵀ)`, for the matrix `T = ⅛ conj(C₈ C₈ᵀ)` of Step 5 of the proof of Lemma 14.13 with `a = 3`,
`b = 1` (the entries of `C₈` being fourth roots of unity, `C₈^{-3} = C₈` and `C₈^{a-b}` is read through
`conj(C₈ C₈ᵀ)`). -/
def T8 (x z : Fin 8) : GaussianInt := star (∑ k : Fin 8, c8 x k * c8 z k)

/-- **The entries of `T`**: `T(x,z)` is one of `±½, ±i/2` if `x₁ = z₁`, and `0` otherwise. So a vertex of degree two
ties a colour to the four colours with the same bit `x₁`. -/
theorem T8_entries : ∀ x z : Fin 8,
    (bit1 x = bit1 z → T8 x z = 4 ∨ T8 x z = -4 ∨ T8 x z = ⟨0, 4⟩ ∨ T8 x z = ⟨0, -4⟩) ∧
      (bit1 x ≠ bit1 z → T8 x z = 0) := by
  decide +kernel

/-- `8V_y`, for the matrices `V_y(x,z) = T(x,z) conj(C₈(x,y))³ C₈(z,y)` of the weight. -/
def Vw (y : Fin 8) : Matrix (Fin 8) (Fin 8) GaussianInt := Matrix.of fun x z => T8 x z * star (c8 x y) ^ 3 * c8 z y

/-- `8V_c` for the four classes `c = y mod 4` of the weight. -/
def Wlit : Fin 4 → Matrix (Fin 8) (Fin 8) GaussianInt :=
  ![!![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨4, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, -4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩;
      ⟨-4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, -4⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -4⟩, ⟨4, 0⟩],
    !![⟨-4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, -4⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -4⟩, ⟨4, 0⟩;
      ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨4, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, -4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩],
    !![⟨4, 0⟩, ⟨0, -4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, -4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨-4, 0⟩;
      ⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, -4⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩, ⟨4, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩],
    !![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, -4⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩, ⟨4, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩;
      ⟨4, 0⟩, ⟨0, -4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, -4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩;
      ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨-4, 0⟩]]

/-- `8V_y` is the matrix of the class `y mod 4` of the weight. -/
theorem Vw_eq_all : ∀ y : Fin 8, Vw y = Wlit (sqClass y) := by
  decide +kernel

theorem Vw_eq (y : Fin 8) : Vw y = Wlit (sqClass y) := Vw_eq_all y

theorem Wlit_unitary : ∀ c : Fin 4, (Wlit c)ᴴ * Wlit c = 64 := by
  decide +kernel

theorem Wlit_mulVec_one : ∀ c : Fin 4, Wlit c *ᵥ (fun _ => 1) = fun _ => 8 := by
  decide +kernel

/-- **The matrices `V_y` are unitary**: `(8V_y)ᴴ (8V_y) = 64`. -/
theorem Vw_unitary (y : Fin 8) : (Vw y)ᴴ * Vw y = 64 := by
  rw [Vw_eq]
  exact Wlit_unitary _

/-- **The matrices `V_y` fix `1`**: `(8V_y) 1 = 8 · 1`. -/
theorem Vw_mulVec_one (y : Fin 8) : Vw y *ᵥ (fun _ => 1) = fun _ => 8 := by
  rw [Vw_eq]
  exact Wlit_mulVec_one _

/-- **`V_y = V_{y+4}`.** -/
theorem Vw_add_four (y : Fin 8) : Vw (y + 4) = Vw y := by
  rw [Vw_eq, Vw_eq]
  congr 1
  revert y
  decide

theorem Wlit_injective : ∀ c c' : Fin 4, Wlit c = Wlit c' → c = c' := by
  decide +kernel

/-- **The weight has the four classes `{y, y+4}`**: `V_y = V_{y'}` exactly when `y' ∈ {y, y+4}`; so `m_{f'} = 2`,
`r_{f'} = 4`, and all `τ_y = 1`. -/
theorem Vw_eq_iff (y y' : Fin 8) : Vw y = Vw y' ↔ y' = y ∨ y' = y + 4 := by
  rw [Vw_eq, Vw_eq]
  constructor
  · intro h
    have := Wlit_injective _ _ h
    revert y y'
    decide
  · rintro (rfl | rfl)
    · rfl
    · congr 1
      revert y
      decide

/-- The order `0, 1, 4, 5, 2, 3, 6, 7` of the colours. -/
def printOrder : Fin 8 → Fin 8 := ![0, 1, 4, 5, 2, 3, 6, 7]

/-- The printed matrix `[[H, 0], [0, H']]`. -/
def V0Printed : Matrix (Fin 8) (Fin 8) GaussianInt :=
  !![⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨-1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩;
    ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩]

/-- **`V₀` as printed**: in the order `0,1,4,5,2,3,6,7` of the colours, `V₀ = ½ [[H, 0], [0, H']]`, that is,
`8V₀ = 4 [[H, 0], [0, H']]`. -/
theorem Vw_zero_printed : (Vw 0).submatrix printOrder printOrder = (4 : GaussianInt) • V0Printed := by
  decide +kernel

/-- **No `V_y` is a permutation matrix**: a permutation matrix has the entries `0` and `1`, and every `8V_y` has an
entry other than `0` and `8`. -/
theorem Vw_not_permutation : ∀ y : Fin 8, ¬ ∀ x z : Fin 8, Vw y x z = 0 ∨ Vw y x z = 8 := by
  intro y h
  have h₀ := h 0 0
  change T8 0 0 * star (c8 0 y) ^ 3 * c8 0 y = 0 ∨ T8 0 0 * star (c8 0 y) ^ 3 * c8 0 y = 8 at h₀
  clear h
  revert h₀ y
  decide +kernel

end SymPlGH.Paper.ExamplesC8
