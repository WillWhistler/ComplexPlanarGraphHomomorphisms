module

public import SymPlGH.Problem.CoherentSignedMomentProfile
public import SymPlGH.Problem.CubePolynomialFrame

/-!
# Sign normalization within coordinate classes

For each pair of an amplitude exponent and a squared Ising phase,
select one representative phase. Every phase in the same class
differs from it by a sign, which is absorbed into the shore gauge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube unitBit xor character)
open scoped BigOperators Classical

variable {d : ℕ} {K J : Type} [Field K]

/-- The cube Ising phase at the unit bit `i` is `κ i`. -/
theorem cubeIsingPhase_unitBit (κ : Fin d → K) (i : Fin d) :
    cubeIsingPhase κ (unitBit i) = κ i := by
  unfold cubeIsingPhase
  rw [Finset.prod_eq_single i]
  · simp [unitBit]
  · intro j _ hj
    simp [unitBit, hj]
  · simp

/-- For signs `ε` with `ε i ^ 2 = 1`, the cube Ising phase of an exclusive or is the product of the
    phases. -/
theorem cubeIsingPhase_sign_xor (ε : Fin d → K) (signs : ∀ i, ε i ^ 2 = 1) (x y : Cube d) :
    cubeIsingPhase ε (xor x y) = cubeIsingPhase ε x * cubeIsingPhase ε y := by
  unfold cubeIsingPhase
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  cases hx : x j <;> cases hy : y j <;>
    simp [PlanarHom.Boolean.xor, hx, hy, ← pow_two, signs]

/-- With signs squaring to one, the Ising phase squares to one. -/
theorem cubeIsingPhase_sign_sq (ε : Fin d → K) (signs : ∀ i, ε i ^ 2 = 1) (x : Cube d) :
    cubeIsingPhase ε x ^ 2 = 1 := by
  rw [pow_two, ← cubeIsingPhase_sign_xor ε signs, cubeIsingPhase]
  simp [PlanarHom.Boolean.xor]

/-- The cube coordinate product of `x` and `y` is the cube Ising phase of `x` exclusive-or `y`. -/
theorem cubeCoordinateProduct_xor (κ : Fin d → K) (x y : Cube d) :
    cubeCoordinateProduct κ x y = cubeIsingPhase κ (xor x y) := by
  unfold cubeCoordinateProduct cubeIsingPhase
  exact Finset.prod_congr rfl fun j _ => by
    cases hx : x j <;> cases hy : y j <;> simp [PlanarHom.Boolean.xor, hx, hy]

/-- The cube coordinate product is multiplicative. -/
theorem cubeCoordinateProduct_mul (σ τ : Fin d → K) (x y : Cube d) :
    cubeCoordinateProduct (fun i => σ i * τ i) x y =
      cubeCoordinateProduct σ x y * cubeCoordinateProduct τ x y := by
  unfold cubeCoordinateProduct
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by by_cases h : x j = y j <;> simp [h]

/-- The cube coordinate product of the `n`-th powers of `σ` is the `n`-th power of the cube
    coordinate product of `σ`. -/
theorem cubeCoordinateProduct_pow (σ : Fin d → K) (n : ℕ) (x y : Cube d) :
    cubeCoordinateProduct (fun i => σ i ^ n) x y = cubeCoordinateProduct σ x y ^ n := by
  unfold cubeCoordinateProduct
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ => by by_cases h : x j = y j <;> simp [h]

/-- Select one nonzero phase per class and signs relating the
individual phases to it. -/
theorem exists_tiePhaseRepresentatives (β : Fin d → J) (κ : Fin d → K) (live : ∀ j, κ j ≠ 0) :
    ∃ κ₀ ε : Fin d → K, (∀ j, κ₀ j ≠ 0) ∧ (∀ j, ε j ^ 2 = 1) ∧
      (∀ j, κ j = ε j * κ₀ j) ∧
      ∀ i j, β i = β j → κ i ^ 2 = κ j ^ 2 → κ₀ i = κ₀ j := by
  let key (j : Fin d) := (β j, κ j ^ 2)
  let rep (z : Set.range key) := Classical.choose z.property
  have read (j : Fin d) : key (rep ⟨key j, Set.mem_range_self j⟩) = key j :=
    Classical.choose_spec (Set.mem_range_self j)
  let κ₀ (j : Fin d) := κ (rep ⟨key j, Set.mem_range_self j⟩)
  have nz (j : Fin d) : κ₀ j ≠ 0 := live _
  have sq (j : Fin d) : κ₀ j ^ 2 = κ j ^ 2 := congrArg Prod.snd (read j)
  let ε (j : Fin d) := κ j / κ₀ j
  refine ⟨κ₀, ε, nz, ?_, ?_, ?_⟩
  · intro j
    change (κ j / κ₀ j) ^ 2 = 1
    rw [div_pow, sq j]
    exact div_self (pow_ne_zero _ (live j))
  · intro j
    exact (div_mul_cancel₀ (κ j) (nz j)).symm
  · intro i j hb hk
    have same : (⟨key i, Set.mem_range_self i⟩ : Set.range key) =
        ⟨key j, Set.mem_range_self j⟩ := Subtype.ext (Prod.ext hb hk)
    exact congrArg (κ ∘ rep) same

/-- The cube Ising phase sign is a complex character. -/
theorem cubeIsingPhase_sign_complexCharacter (embed : K →+* ℂ)
    (ε : Fin d → K) (signs : ∀ j, ε j ^ 2 = 1) :
    ∃ bits : Cube d, ∀ x, embed (cubeIsingPhase ε x) = (character bits x : ℂ) := by
  let bits (j : Fin d) := decide (embed (ε j) = -1)
  refine ⟨bits, fun x => ?_⟩
  unfold cubeIsingPhase character
  rw [map_prod, show ((∏ i, PlanarHom.Boolean.bitCharacter (bits i) (x i) : ℝ) : ℂ) =
      ∏ i, (PlanarHom.Boolean.bitCharacter (bits i) (x i) : ℂ) from map_prod Complex.ofRealHom _ _]
  apply Finset.prod_congr rfl
  intro j _
  have h := (mul_self_eq_one_iff).mp (by simpa only [pow_two] using signs j)
  cases x j
  · simp [PlanarHom.Boolean.bitCharacter]
  · rcases h with h | h
    · norm_num [PlanarHom.Boolean.bitCharacter, bits, h]
    · simp [PlanarHom.Boolean.bitCharacter, bits, h]

end SymPlGH.TwoSorted
