module

public import SymPlGH.Paper.OrderEightFamily.Defs
public import SymPlGH.Problem.Binary.BinaryFiniteType

/-!
# Cores of the matrices of Section 46.4

A matrix of the class, scaled so that its first entry is `1`, is `M = D K D` with
`D = diag(M (x, 0))` and a *core* `K`: a symmetric matrix with entries in `{±1, ±i}`, first row
and column `1`, and rows pairwise orthogonal or equal.

The twelve cores that pass the two gadgets of degree four at the inner vertex are
`K (x, y) = i ^ (xᵀ b y)` on bit vectors `x = (x₀, x₁, x₂)`, for twelve symmetric matrices `b`
over `ℤ/4`, written `(b₀₀, b₀₁, b₀₂, b₁₁, b₁₂, b₂₂)`; a core with `m` twin classes is used at
every order `n` divisible by `m`, the colour `x` lying in the class `x mod m`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open scoped ComplexConjugate

/-- A core: symmetric, entries in `{±1, ±i}`, first row and column `1`, rows pairwise orthogonal
or equal. -/
structure IsCore {n : ℕ} [NeZero n] (K : Matrix (Fin n) (Fin n) ℂ) : Prop where
  symm : ∀ x y, K x y = K y x
  entry : ∀ x y, IsFourthRoot (K x y)
  first : ∀ x, K 0 x = 1
  rows : ∀ x y, (∑ z, K x z * conj (K y z) = 0) ∨ ∀ z, K x z = K y z

/-- The bit `j` of a colour of `Fin 8`, as an element of `ℤ/4`. -/
def bit (x : ℕ) (j : ℕ) : ZMod 4 := ((x / 2 ^ j) % 2 : ℕ)

/-- `xᵀ b y` for `b = (b₀₀, b₀₁, b₀₂, b₁₁, b₁₂, b₂₂)`. -/
def coreBilinear (b : List (ZMod 4)) (x y : ℕ) : ZMod 4 :=
  let c := fun j k => match j, k with
    | 0, 0 => b.getD 0 0 | 0, 1 => b.getD 1 0 | 1, 0 => b.getD 1 0
    | 0, 2 => b.getD 2 0 | 2, 0 => b.getD 2 0 | 1, 1 => b.getD 3 0
    | 1, 2 => b.getD 4 0 | 2, 1 => b.getD 4 0 | _, _ => b.getD 5 0
  ∑ j : Fin 3, ∑ k : Fin 3, c j.val k.val * bit x j.val * bit y k.val

/-- The twelve cores: the form `b` and the number `m` of twin classes. -/
def twelveCores : List (List (ZMod 4) × ℕ) :=
  [([0, 0, 0, 0, 0, 0], 1),
   ([2, 0, 0, 0, 0, 0], 2),
   ([0, 2, 0, 0, 0, 0], 4),
   ([2, 2, 0, 0, 0, 0], 4),
   ([1, 2, 0, 0, 0, 0], 4),
   ([3, 2, 0, 0, 0, 0], 4),
   ([0, 0, 2, 2, 0, 0], 8),
   ([1, 0, 2, 2, 0, 0], 8),
   ([0, 1, 2, 2, 0, 0], 8),
   ([1, 1, 2, 2, 0, 0], 8),
   ([2, 1, 2, 2, 0, 0], 8),
   ([3, 1, 2, 2, 0, 0], 8)]

/-- The core `b` with `m` twin classes at order `n`: the colour `x` lies in the class `x mod m`. -/
noncomputable def canonicalCore (b : List (ZMod 4)) (m n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ofExponents fun x y => coreBilinear b (x.val % m) (y.val % m)

/-- The value of the path with two edges and a loop at the inner vertex. -/
noncomputable def loopPathValue {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (p : Fin 2 → Fin n) : ℂ :=
  ∑ z, K (p 0) z * K (p 1) z * K z z

/-- The value of the path of two double edges. -/
noncomputable def doublePathValue {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (p : Fin 2 → Fin n) : ℂ :=
  ∑ z, K (p 0) z ^ 2 * K (p 1) z ^ 2

/-- The statement of the classification of cores: a core of order at most eight whose two path
values above are torsion is, after a renumbering of the colours fixing `0`, one of the twelve. -/
def CoreClassification : Prop :=
  ∀ {n : ℕ} [NeZero n], n ≤ 8 → ∀ K : Matrix (Fin n) (Fin n) ℂ, IsCore K →
    SymPlGH.HasTorsionRatios (loopPathValue K) → SymPlGH.HasTorsionRatios (doublePathValue K) →
    ∃ b m, (b, m) ∈ twelveCores ∧ m ∣ n ∧ ∃ σ : Equiv.Perm (Fin n), σ 0 = 0 ∧
      ∀ x y, K (σ x) (σ y) = canonicalCore b m n x y

end SymPlGH.Paper.OrderEightFamily
