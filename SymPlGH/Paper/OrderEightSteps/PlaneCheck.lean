module

public import SymPlGH.Paper.OrderEightFamily.GroupCheck

/-!
# Torsion transforms on `𝔽₂²`: the finite check

The functions `g` on `𝔽₂²` with values in the set `𝒱` of `0`, `±1, ±i` and `(1 + i) ζ`, `ζ` a
fourth root of unity, written by four codes in `Fin 9`, and their transforms
`ĝ(u) = ∑_y g(y) (-1)^(u₀ y₀ + u₁ y₁)` over `ℤ[i]`. For every such `g` not identically zero whose
transform is torsion, `planeConclusion g` holds: the conclusions of Lemma 50.27 over `ℤ[i]`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightSteps

open SymPlGH.Paper.OrderEightFamily

/-- The plane `𝔽₂²`. -/
abbrev Plane := ZMod 2 × ZMod 2

/-- The exponent `u₀ y₀ + u₁ y₁` of the transform. -/
def planeSign (u y : Plane) : ZMod 2 := u.1 * y.1 + u.2 * y.2

/-- The transform over `ℤ[i]`. -/
def gaussTransform (g : Plane → GaussianInt) (u : Plane) : GaussianInt :=
  ∑ y, g y * (if planeSign u y = 0 then 1 else -1)

/-- The nine elements of `𝒱`: `0`, the four fourth roots of unity and their products with
`1 + i`. -/
def planeValue : Fin 9 → GaussianInt :=
  ![0, 1, ⟨0, 1⟩, -1, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨1, -1⟩]

/-- The function with the codes `a, b, c, d` at `00, 10, 01, 11`. -/
def codeFn (a b c d : Fin 9) (y : Plane) : GaussianInt :=
  if y = (0, 0) then planeValue a else if y = (1, 0) then planeValue b
  else if y = (0, 1) then planeValue c else planeValue d

/-- `x` is `±i` times `y`. -/
def SkewTo (x y : GaussianInt) : Prop := x = ⟨0, 1⟩ * y ∨ x = ⟨0, -1⟩ * y

instance (x y : GaussianInt) : Decidable (SkewTo x y) := by unfold SkewTo; infer_instance

/-- The matrix of the level, over `ℤ[i]`. -/
def gaussLevelEntries (g : Plane → GaussianInt) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (if SkewTo (g (1, 0)) (g (0, 0)) then 1 else 0,
   if g (0, 0) * g (1, 1) = -(g (1, 0) * g (0, 1)) then 1 else 0,
   if SkewTo (g (0, 1)) (g (0, 0)) then 1 else 0)

/-- The rank over `𝔽₂` of the symmetric matrix `(b₀₀ b₀₁; b₀₁ b₁₁)`. -/
def rankTwo (b : ZMod 2 × ZMod 2 × ZMod 2) : ℕ :=
  if b.1 * b.2.2 + b.2.1 ≠ 0 then 2 else if b = (0, 0, 0) then 0 else 1

/-- The level statements over `ℤ[i]`, with `N` the squared absolute value of a value of `ĝ`. -/
def LevelAt (g : Plane → GaussianInt) (N : ℤ) : Prop :=
  (∀ y : Plane, (∀ y', g y' ≠ 0 ↔ y' = y) → N = 1) ∧
  (∀ y y' : Plane, y ≠ y' → (∀ y'', g y'' ≠ 0 ↔ y'' = y ∨ y'' = y') →
    ((g y' = g y ∨ g y' = -g y) → N = 4) ∧ (¬ (g y' = g y ∨ g y' = -g y) → N = 2)) ∧
  ((∀ y, g y ≠ 0) → N * 2 ^ rankTwo (gaussLevelEntries g) = 16)

instance (g : Plane → GaussianInt) (N : ℤ) : Decidable (LevelAt g N) := by
  unfold LevelAt
  refine instDecidableAnd (dp := ?_) (dq := ?_)
  · infer_instance
  · refine instDecidableAnd (dp := ?_) (dq := ?_)
    · infer_instance
    · infer_instance

/-- The conclusions of Lemma 50.27 over `ℤ[i]`. -/
def PlaneConclusion (g : Plane → GaussianInt) : Prop :=
  (∀ y y', g y ≠ 0 → g y' ≠ 0 → (g y).norm = (g y').norm) ∧
  ((Finset.univ.filter fun y => g y ≠ 0).card = 1 ∨ (Finset.univ.filter fun y => g y ≠ 0).card = 2 ∨
    (Finset.univ.filter fun y => g y ≠ 0).card = 4) ∧
  ((∀ y, g y ≠ 0) → g (0, 0) * g (1, 1) = g (1, 0) * g (0, 1) ∨
    g (0, 0) * g (1, 1) = -(g (1, 0) * g (0, 1))) ∧
  QMarkTest g ∧
  ((∀ y, g y ≠ 0 → (g y).norm = 1) → ∃ u₀, gaussTransform g u₀ ≠ 0 ∧
    (∀ u, gaussTransform g u ≠ 0 → (gaussTransform g u).norm = (gaussTransform g u₀).norm) ∧
    LevelAt g (gaussTransform g u₀).norm)

noncomputable instance (g : Plane → GaussianInt) : Decidable (PlaneConclusion g) := by
  unfold PlaneConclusion; infer_instance

/-- **The finite check.** -/
theorem plane_check : ∀ a b c d : Fin 9, (∃ y, codeFn a b c d y ≠ 0) →
    GaussTorsion (gaussTransform (codeFn a b c d)) → PlaneConclusion (codeFn a b c d) := by
  decide +kernel

end SymPlGH.Paper.OrderEightSteps
