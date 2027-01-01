module

public import SymPlGH.Problem.ConjugateBridgeCorrelations

/-!
# Cancelling a factored set of bridge coordinates

When the profile splits across a partition of the cube coordinates,
the relative bridge polynomial splits across the same partition.
Fixing the lower boundary coordinates leaves a common nonzero
diagonal factor in every cell of an interval identity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube xor unitBit)
open scoped BigOperators Classical

variable {d lo hi : ℕ}

/-- Combine cube states across a partition of the coordinate set. -/
def cubeJoin (e : Fin lo ⊕ Fin hi ≃ Fin d) (x : Cube lo) (y : Cube hi) : Cube d :=
  fun j => Sum.elim x y (e.symm j)

/-- Joining two cube points reads the first point on the first block of coordinates. -/
@[simp] theorem cubeJoin_inl (e : Fin lo ⊕ Fin hi ≃ Fin d) (x : Cube lo) (y : Cube hi) (j : Fin lo) :
    cubeJoin e x y (e (.inl j)) = x j := by simp [cubeJoin]

/-- Joining two cube points reads the second point on the second block of coordinates. -/
@[simp] theorem cubeJoin_inr (e : Fin lo ⊕ Fin hi ≃ Fin d) (x : Cube lo) (y : Cube hi) (j : Fin hi) :
    cubeJoin e x y (e (.inr j)) = y j := by simp [cubeJoin]

/-- The coordinate partition is a bijection on complete states. -/
def cubeSplit (e : Fin lo ⊕ Fin hi ≃ Fin d) : Cube d ≃ Cube lo × Cube hi where
  toFun x := (fun j => x (e (.inl j)), fun j => x (e (.inr j)))
  invFun x := cubeJoin e x.1 x.2
  left_inv x := by
    funext j
    obtain ⟨j, rfl⟩ := e.surjective j
    cases j <;> simp
  right_inv x := by
    apply Prod.ext <;> funext j <;> simp

/-- Splitting a joined cube point recovers the two points. -/
@[simp] theorem cubeSplit_join (e : Fin lo ⊕ Fin hi ≃ Fin d) (x : Cube lo) (y : Cube hi) :
    cubeSplit e (cubeJoin e x y) = (x, y) := (cubeSplit e).apply_symm_apply (x, y)

/-- Flipping a left-block coordinate of a joined cube point flips that coordinate of the left
    point. -/
theorem cubeFlip_join_left (e : Fin lo ⊕ Fin hi ≃ Fin d) (x : Cube lo) (y : Cube hi) (i : Fin lo) :
    cubeFlip (cubeJoin e x y) (e (.inl i)) = cubeJoin e (cubeFlip x i) y := by
  funext j
  obtain ⟨j, rfl⟩ := e.surjective j
  cases j <;> simp [cubeFlip, PlanarHom.Boolean.xor, unitBit]

/-- Flipping a right-block coordinate of a joined cube point flips that coordinate of the right
    point. -/
theorem cubeFlip_join_right (e : Fin lo ⊕ Fin hi ≃ Fin d) (x : Cube lo) (y : Cube hi) (i : Fin hi) :
    cubeFlip (cubeJoin e x y) (e (.inr i)) = cubeJoin e x (cubeFlip y i) := by
  funext j
  obtain ⟨j, rfl⟩ := e.surjective j
  cases j <;> simp [cubeFlip, PlanarHom.Boolean.xor, unitBit]

/-- If `z` lies in the cube interval between `x` and `y`, then joining all three with the same
    first block keeps `z` between the other two. -/
theorem cubeJoin_interval (e : Fin lo ⊕ Fin hi ≃ Fin d) (a : Cube lo)
    {x z y : Cube hi} (within : InCubeInterval x z y) :
    InCubeInterval (cubeJoin e a x) (cubeJoin e a z) (cubeJoin e a y) := by
  intro j
  obtain ⟨j, rfl⟩ := e.surjective j
  cases j with
  | inl k => exact Or.inl (by simp)
  | inr k => simpa using within k

private def bridgeRelativeTerm (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (x y u v : Cube d) : Polynomial ℂ :=
  Polynomial.C (p u * star (p v) *
    ∏ j, ω j ^ bridgeCoordinateExcess (x j) (y j) (u j) (v j)) *
      Polynomial.X ^ bridgeExcessWeight weights x y u v

/-- The relative bridge polynomial factors over a split of the coordinates. -/
theorem bridgeRelativePolynomial_coordinateFactor
    (e : Fin lo ⊕ Fin hi ≃ Fin d)
    (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (lower : Cube lo → ℂ) (upper : Cube hi → ℂ)
    (factor : ∀ x y, p (cubeJoin e x y) = lower x * upper y)
    (x₁ y₁ : Cube lo) (x₂ y₂ : Cube hi) :
    bridgeRelativePolynomial weights ω p (cubeJoin e x₁ x₂) (cubeJoin e y₁ y₂) =
      bridgeRelativePolynomial (fun i => weights (e (.inl i))) (fun i => ω (e (.inl i))) lower x₁ y₁ *
      bridgeRelativePolynomial (fun i => weights (e (.inr i))) (fun i => ω (e (.inr i))) upper x₂ y₂ := by
  let L := bridgeRelativeTerm (fun i => weights (e (.inl i))) (fun i => ω (e (.inl i))) lower x₁ y₁
  let H := bridgeRelativeTerm (fun i => weights (e (.inr i))) (fun i => ω (e (.inr i))) upper x₂ y₂
  let T := bridgeRelativeTerm weights ω p (cubeJoin e x₁ x₂) (cubeJoin e y₁ y₂)
  have terms (u₁ v₁ : Cube lo) (u₂ v₂ : Cube hi) :
      T (cubeJoin e u₁ u₂) (cubeJoin e v₁ v₂) = L u₁ v₁ * H u₂ v₂ := by
    simp only [T, L, H, bridgeRelativeTerm, factor, star_mul, bridgeExcessWeight]
    rw [← Fintype.sum_equiv e _ _ (by intro i; rfl),
      ← Fintype.prod_equiv e _ _ (by intro i; rfl)]
    rw [Fintype.sum_sum_type, Fintype.prod_sum_type]
    simp only [cubeJoin_inl, cubeJoin_inr, map_mul, pow_add]
    ring
  change (∑ u, ∑ v, T u v) = (∑ u, ∑ v, L u v) * ∑ u, ∑ v, H u v
  let uPair := (cubeSplit e)
  calc
    _ = ∑ u : Cube lo × Cube hi, ∑ v : Cube lo × Cube hi, L u.1 v.1 * H u.2 v.2 := by
      apply Fintype.sum_equiv uPair
      intro u
      apply Fintype.sum_equiv uPair
      intro v
      have recover (z : Cube d) : cubeJoin e (uPair z).1 (uPair z).2 = z :=
        uPair.symm_apply_apply z
      simpa only [recover] using terms (uPair u).1 (uPair v).1 (uPair u).2 (uPair v).2
    _ = _ := by
      have inner (u : Cube lo × Cube hi) :
          (∑ v : Cube lo × Cube hi, L u.1 v.1 * H u.2 v.2) =
            (∑ v₁, L u.1 v₁) * ∑ v₂, H u.2 v₂ := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      simp_rw [inner, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

/-- The relative bridge norm polynomial factors over a split of the coordinates. -/
theorem bridgeRelativeNormPolynomial_coordinateFactor
    (e : Fin lo ⊕ Fin hi ≃ Fin d) (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (lower : Cube lo → ℂ) (upper : Cube hi → ℂ)
    (factor : ∀ x y, p (cubeJoin e x y) = lower x * upper y)
    (x₁ y₁ : Cube lo) (x₂ y₂ : Cube hi) :
    bridgeRelativeNormPolynomial weights ω p (cubeJoin e x₁ x₂) (cubeJoin e y₁ y₂) =
      bridgeRelativeNormPolynomial (fun i => weights (e (.inl i))) (fun i => ω (e (.inl i))) lower x₁ y₁ *
      bridgeRelativeNormPolynomial (fun i => weights (e (.inr i))) (fun i => ω (e (.inr i))) upper x₂ y₂ := by
  simp only [bridgeRelativeNormPolynomial,
    bridgeRelativePolynomial_coordinateFactor e weights ω p lower upper factor,
    complexPolynomialNormSquare, Polynomial.map_mul]
  ring

/-- Removing a set of factored coordinates preserves every exact
relative bridge interval identity. -/
theorem bridgeRelativeNormPolynomial_interval_of_coordinateFactor
    (e : Fin lo ⊕ Fin hi ≃ Fin d) (weights : Fin d → ℕ) (positive : ∀ i, 0 < weights i)
    (ω : Fin d → ℂ) (p : Cube d → ℂ) (lower : Cube lo → ℂ) (upper : Cube hi → ℂ)
    (factor : ∀ x y, p (cubeJoin e x y) = lower x * upper y)
    (unit : ∀ x, lower x * star (lower x) = 1)
    (interval : ∀ x z y, InCubeInterval x z y →
      bridgeRelativeNormPolynomial weights ω p x z * bridgeRelativeNormPolynomial weights ω p z y =
      bridgeRelativeNormPolynomial weights ω p x y * bridgeRelativeNormPolynomial weights ω p z z)
    (x z y : Cube hi) (within : InCubeInterval x z y) :
    let R := bridgeRelativeNormPolynomial (fun i => weights (e (.inr i))) (fun i => ω (e (.inr i))) upper
    R x z * R z y = R x y * R z z := by
  let a : Cube lo := fun _ => false
  let L := bridgeRelativeNormPolynomial (fun i => weights (e (.inl i))) (fun i => ω (e (.inl i))) lower a a
  have c := bridgeRelativePolynomial_constant (fun i => weights (e (.inl i)))
    (fun i => positive (e (.inl i))) (fun i => ω (e (.inl i))) lower unit a a
  rw [cubeInterval_card, show cubeDifferences a a = ∅ by ext i; simp, Finset.card_empty,
    pow_zero, Nat.cast_one] at c
  have live : L ≠ 0 := by
    intro zero
    have h := congrArg (fun P : Polynomial ℂ => P.coeff 0) zero
    simp [L, bridgeRelativeNormPolynomial, complexPolynomialNormSquare, Polynomial.mul_coeff_zero,
      Polynomial.coeff_map, c] at h
  have h := interval (cubeJoin e a x) (cubeJoin e a z) (cubeJoin e a y) (cubeJoin_interval e a within)
  simp only [bridgeRelativeNormPolynomial_coordinateFactor e weights ω p lower upper factor] at h
  dsimp only
  apply mul_left_cancel₀ (mul_ne_zero live live)
  change (L * _) * (L * _) = (L * _) * (L * _) at h
  linear_combination h

end SymPlGH.TwoSorted
