module

public import SymPlGH.Complexity.PolynomialBound

/-!
# Algebra of polynomially bounded numeric resources

These closure lemmas keep bit-cost estimates modular. Each function
is bounded by a fixed monomial in the same source-size measure;
addition, multiplication, maximum, fixed powers, and evaluation of
a fixed natural-coefficient polynomial preserve that property.
-/

@[expose] public section

namespace SymPlGH.Complexity

variable {α : Type*} {source : α → ℕ}

/-- A constant function is polynomially bounded in any source size. -/
theorem PolynomiallyBoundedBy.const (value : ℕ) :
    PolynomiallyBoundedBy (fun _ : α => value) source := by
  refine ⟨value, 0, ?_⟩
  intro _
  simp

/-- The sum of two polynomially bounded functions is polynomially bounded. -/
theorem PolynomiallyBoundedBy.add
    {first second : α → ℕ}
    (hfirst : PolynomiallyBoundedBy first source)
    (hsecond : PolynomiallyBoundedBy second source) :
    PolynomiallyBoundedBy
      (fun input => first input + second input) source := by
  rcases hfirst with ⟨c₁, e₁, h₁⟩
  rcases hsecond with ⟨c₂, e₂, h₂⟩
  refine ⟨c₁ + c₂, e₁ + e₂, ?_⟩
  intro input
  let q := source input + 1
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hp₁ : q ^ e₁ ≤ q ^ (e₁ + e₂) :=
    Nat.pow_le_pow_right hq (by omega)
  have hp₂ : q ^ e₂ ≤ q ^ (e₁ + e₂) :=
    Nat.pow_le_pow_right hq (by omega)
  calc
    first input + second input ≤ c₁ * q ^ e₁ + c₂ * q ^ e₂ :=
      Nat.add_le_add (h₁ input) (h₂ input)
    _ ≤ c₁ * q ^ (e₁ + e₂) + c₂ * q ^ (e₁ + e₂) :=
      Nat.add_le_add
        (Nat.mul_le_mul_left c₁ hp₁)
        (Nat.mul_le_mul_left c₂ hp₂)
    _ = (c₁ + c₂) * q ^ (e₁ + e₂) := by ring

/-- The product of two polynomially bounded functions is polynomially bounded. -/
theorem PolynomiallyBoundedBy.mul
    {first second : α → ℕ}
    (hfirst : PolynomiallyBoundedBy first source)
    (hsecond : PolynomiallyBoundedBy second source) :
    PolynomiallyBoundedBy
      (fun input => first input * second input) source := by
  rcases hfirst with ⟨c₁, e₁, h₁⟩
  rcases hsecond with ⟨c₂, e₂, h₂⟩
  refine ⟨c₁ * c₂, e₁ + e₂, ?_⟩
  intro input
  calc
    first input * second input ≤
        (c₁ * (source input + 1) ^ e₁) *
          (c₂ * (source input + 1) ^ e₂) :=
      Nat.mul_le_mul (h₁ input) (h₂ input)
    _ = (c₁ * c₂) *
          (source input + 1) ^ (e₁ + e₂) := by
      rw [pow_add]
      ring

/-- The pointwise maximum of two polynomially bounded functions is polynomially bounded. -/
theorem PolynomiallyBoundedBy.max
    {first second : α → ℕ}
    (hfirst : PolynomiallyBoundedBy first source)
    (hsecond : PolynomiallyBoundedBy second source) :
    PolynomiallyBoundedBy
      (fun input => max (first input) (second input)) source := by
  exact (hfirst.add hsecond).mono_output
    (fun input => max_le_iff.mpr
      ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩)

/-- A fixed power of a polynomially bounded function is polynomially bounded. -/
theorem PolynomiallyBoundedBy.pow
    {value : α → ℕ}
    (hvalue : PolynomiallyBoundedBy value source)
    (exponent : ℕ) :
    PolynomiallyBoundedBy
      (fun input => value input ^ exponent) source := by
  rcases hvalue with ⟨c, e, h⟩
  refine ⟨c ^ exponent, e * exponent, ?_⟩
  intro input
  calc
    value input ^ exponent ≤
        (c * (source input + 1) ^ e) ^ exponent :=
      Nat.pow_le_pow_left (h input) exponent
    _ = c ^ exponent *
          (source input + 1) ^ (e * exponent) := by
      simp [mul_pow, pow_mul]

end SymPlGH.Complexity
