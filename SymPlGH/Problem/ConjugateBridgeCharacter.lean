module

public import SymPlGH.Problem.ConjugateBridgeCoordinateFactor

/-!
# Sign-character necessity from the bridge and level identities

A level identity for one tied class may also contain displacements
supported on strictly lighter coordinates. After those coordinates
have fixed signs, their terms are a common scalar times the profile.
The relative bridge identities descend to the remaining cube.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube character xor)
open scoped BigOperators Classical

variable {d lo hi : ℕ}

private abbrev phaseSign (bit : Bool) : ℂ := if bit then -1 else 1

private theorem phaseSign_mul_self (bit : Bool) : phaseSign bit * phaseSign bit = 1 := by
  cases bit <;> simp [phaseSign]

private theorem characterC_mul_self (bits x : Cube d) :
    (character bits x : ℂ) * (character bits x : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, PlanarHom.Boolean.character_mul_self, Complex.ofReal_one]

private theorem characterC_unit (bits x : Cube d) :
    (character bits x : ℂ) * star (character bits x : ℂ) = 1 := by
  rw [Complex.star_def, Complex.conj_ofReal, characterC_mul_self]

private theorem characterC_flip (bits x : Cube d) (i : Fin d) :
    (character bits (cubeFlip x i) : ℂ) = phaseSign (bits i) * (character bits x : ℂ) := by
  rw [cubeFlip, PlanarHom.Boolean.character_flip, Complex.ofReal_mul]
  cases bits i <;> simp [phaseSign]

private theorem characterC_at_zero (bits : Cube d) :
    (character bits (fun _ => false) : ℂ) = 1 := by
  rw [PlanarHom.Boolean.character_symm, PlanarHom.Boolean.character_zero, Complex.ofReal_one]

private theorem profile_factor_character (e : Fin lo ⊕ Fin hi ≃ Fin d)
    (p : Cube d → ℂ) (bits : Cube lo)
    (flips : ∀ (i : Fin lo) (x : Cube d), p (cubeFlip x (e (.inl i))) = phaseSign (bits i) * p x)
    (x : Cube lo) (y : Cube hi) :
    p (cubeJoin e x y) = (character bits x : ℂ) * p (cubeJoin e (fun _ => false) y) := by
  let g (u : Cube lo) := p (cubeJoin e u y) * (character bits u : ℂ)
  have same (u : Cube lo) (i : Fin lo) : g u = g (cubeFlip u i) := by
    unfold g
    rw [← cubeFlip_join_left, flips, characterC_flip]
    calc
      _ = (phaseSign (bits i) * phaseSign (bits i)) * (p (cubeJoin e u y) * (character bits u : ℂ)) := by
        rw [phaseSign_mul_self, one_mul]
      _ = _ := by ring
  have invariance := cubeFunction_eq_of_flips g same x (fun _ => false)
  change p (cubeJoin e x y) * (character bits x : ℂ) =
    p (cubeJoin e (fun _ => false) y) * (character bits (fun _ => false) : ℂ) at invariance
  rw [characterC_at_zero, mul_one] at invariance
  calc
    _ = (p (cubeJoin e x y) * (character bits x : ℂ)) * (character bits x : ℂ) := by
      rw [mul_assoc, characterC_mul_self, mul_one]
    _ = _ := by rw [invariance, mul_comm]

/-- The level equation for a coordinate class. Its other displacements
are supported at strictly smaller weights. -/
structure BridgeLevelIdentity (weights : Fin d → ℕ) (p : Cube d → ℂ) (i : Fin d) where
  members : Finset (Fin d)
  member : i ∈ members
  tied : ∀ j ∈ members, weights j = weights i
  lowerShifts : Finset (Cube d)
  supported : ∀ v ∈ lowerShifts, ∀ j, v j = true → weights j < weights i
  coefficient : Cube d → ℂ
  value : ℂ
  equation : ∀ x : Cube d,
    (∑ j ∈ members, p (cubeFlip x j)) +
      (∑ v ∈ lowerShifts, coefficient v * p (xor x v)) = value * p x

private theorem cubeJoin_xor_low (e : Fin lo ⊕ Fin hi ≃ Fin d) (x : Cube hi) (v : Cube d)
    (absent : ∀ j : Fin hi, v (e (.inr j)) = false) :
    xor (cubeJoin e (fun _ => false) x) v =
      cubeJoin e (fun j => v (e (.inl j))) x := by
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j with
  | inl j => simp [PlanarHom.Boolean.xor]
  | inr j => simp [PlanarHom.Boolean.xor, absent j]

private theorem bridgeLevel_sign_of_smaller (weights : Fin d → ℕ) (positive : ∀ j, 0 < weights j)
    (ω : Fin d → ℂ) (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1)
    (edgeRealLive : ∀ i, (ω i).re ≠ 0)
    (squareRealLive : ∀ i j, i ≠ j → weights i = weights j → (ω i * ω j).re ≠ 0)
    (interval : ∀ x z y, InCubeInterval x z y →
      bridgeRelativeNormPolynomial weights ω p x z * bridgeRelativeNormPolynomial weights ω p z y =
      bridgeRelativeNormPolynomial weights ω p x y * bridgeRelativeNormPolynomial weights ω p z z)
    (i : Fin d) (level : BridgeLevelIdentity weights p i)
    (smaller : ∀ j, weights j < weights i → ∃ b : Bool,
      ∀ x, p (cubeFlip x j) = phaseSign b * p x) :
    ∃ b : Bool, ∀ x, p (cubeFlip x i) = phaseSign b * p x := by
  let m := weights i
  let Lower := {j : Fin d // weights j < m}
  let Higher := {j : Fin d // ¬ weights j < m}
  let low : Fin (Fintype.card Lower) ≃ Lower := (Fintype.equivFin Lower).symm
  let high : Fin (Fintype.card Higher) ≃ Higher := (Fintype.equivFin Higher).symm
  let e := (Equiv.sumCongr low high).trans (Equiv.sumCompl (fun j : Fin d => weights j < m))
  let includeHigh : Fin (Fintype.card Higher) ↪ Fin d :=
    ⟨fun j => e (.inr j), fun _ _ h => Sum.inr.inj (e.injective h)⟩
  have lowIndex (j : Fin (Fintype.card Lower)) : weights (e (.inl j)) < m := (low j).property
  have highIndex (j : Fin (Fintype.card Higher)) : m ≤ weights (e (.inr j)) :=
    Nat.le_of_not_gt (high j).property
  have flips (j : Fin (Fintype.card Lower)) := smaller (e (.inl j)) (lowIndex j)
  choose bits flip using flips
  let lower (x : Cube (Fintype.card Lower)) := (character bits x : ℂ)
  let upper (x : Cube (Fintype.card Higher)) := p (cubeJoin e (fun _ => false) x)
  have factor (x : Cube (Fintype.card Lower)) (y : Cube (Fintype.card Higher)) :
      p (cubeJoin e x y) = lower x * upper y := profile_factor_character e p bits flip x y
  let subWeights (j : Fin (Fintype.card Higher)) := weights (e (.inr j))
  let subOmega (j : Fin (Fintype.card Higher)) := ω (e (.inr j))
  have upperInterval := bridgeRelativeNormPolynomial_interval_of_coordinateFactor e weights positive ω
    p lower upper factor (characterC_unit bits) interval
  let S : Finset (Fin (Fintype.card Higher)) := Finset.univ.filter (fun j => includeHigh j ∈ level.members)
  have mapped : S.map includeHigh = level.members := by
    ext j
    constructor
    · rintro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
      exact (Finset.mem_filter.mp ha).2
    · intro hj
      obtain ⟨index, rfl⟩ := e.surjective j
      cases index with
      | inl a => exact False.elim ((Nat.ne_of_lt (lowIndex a)) (level.tied _ hj))
      | inr a => exact Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  have tied (j : Fin (Fintype.card Higher)) (hj : j ∈ S) : subWeights j = m :=
    level.tied _ (Finset.mem_filter.mp hj).2
  have shifted (v : Cube d) (hv : v ∈ level.lowerShifts) (x : Cube (Fintype.card Higher)) :
      p (xor (cubeJoin e (fun _ => false) x) v) =
        lower (fun j => v (e (.inl j))) * upper x := by
    rw [cubeJoin_xor_low e x v (fun j => ?_), factor]
    cases h : v (e (.inr j))
    · rfl
    · exact False.elim ((Nat.not_lt_of_ge (highIndex j)) (level.supported v hv _ h))
  let c := ∑ v ∈ level.lowerShifts, level.coefficient v * lower (fun j => v (e (.inl j)))
  have equation (x : Cube (Fintype.card Higher)) :
      (∑ j ∈ S, upper (cubeFlip x j)) = (level.value - c) * upper x := by
    have old := level.equation (cubeJoin e (fun _ => false) x)
    rw [← mapped, Finset.sum_map] at old
    change (∑ j ∈ S, p (cubeFlip (cubeJoin e (fun _ => false) x) (e (.inr j)))) +
      (∑ v ∈ level.lowerShifts, level.coefficient v * p (xor (cubeJoin e (fun _ => false) x) v)) =
      level.value * upper x at old
    simp only [cubeFlip_join_right] at old
    have lowerTerm : (∑ v ∈ level.lowerShifts,
        level.coefficient v * p (xor (cubeJoin e (fun _ => false) x) v)) = c * upper x := by
      unfold c
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v hv
      rw [shifted v hv x, mul_assoc]
    rw [lowerTerm] at old
    unfold upper
    linear_combination old
  have signs := bridgeFlip_sign_of_intervals subWeights m (positive i) highIndex subOmega upper
    (fun x => unit (cubeJoin e (fun _ => false) x))
    (fun j _ => edgeRealLive _)
    (fun a b ne ha hb => squareRealLive _ _ (fun h => ne (Sum.inr.inj (e.injective h))) (ha.trans hb.symm))
    upperInterval S tied (level.value - c) equation
  have iMapped : i ∈ S.map includeHigh := mapped.symm ▸ level.member
  obtain ⟨j, hj, read⟩ := Finset.mem_map.mp iMapped
  obtain ⟨sign, signValue, ratio⟩ := signs j hj
  have choice : ∃ b : Bool, sign = phaseSign b := by
    rcases signValue with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨bit, bitRead⟩ := choice
  refine ⟨bit, fun x => ?_⟩
  obtain ⟨pair, rfl⟩ := (cubeSplit e).symm.surjective x
  obtain ⟨a, b⟩ := pair
  change e (.inr j) = i at read
  change p (cubeFlip (cubeJoin e a b) i) = phaseSign bit * p (cubeJoin e a b)
  rw [← read, cubeFlip_join_right e, factor a (cubeFlip b j), factor a b, ratio, bitRead]
  ring

/-- Ascending induction over the weights gives a sign character on
the whole cube. Only the original bridge interval law is needed. -/
theorem character_of_bridgeLevelIdentities (weights : Fin d → ℕ) (positive : ∀ i, 0 < weights i)
    (ω : Fin d → ℂ) (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1)
    (edgeRealLive : ∀ i, (ω i).re ≠ 0)
    (squareRealLive : ∀ i j, i ≠ j → weights i = weights j → (ω i * ω j).re ≠ 0)
    (interval : ∀ x z y, InCubeInterval x z y →
      bridgeRelativeNormPolynomial weights ω p x z * bridgeRelativeNormPolynomial weights ω p z y =
      bridgeRelativeNormPolynomial weights ω p x y * bridgeRelativeNormPolynomial weights ω p z z)
    (levels : ∀ i, Nonempty (BridgeLevelIdentity weights p i)) :
    ∃ bits : Cube d, ∀ x, p x = p (fun _ => false) * (character bits x : ℂ) := by
  have h (m : ℕ) : ∀ i, weights i = m → ∃ b : Bool,
      ∀ x, p (cubeFlip x i) = phaseSign b * p x := by
    induction m using Nat.strong_induction_on with
    | ind m prior =>
      intro i h_i
      obtain ⟨level⟩ := levels i
      exact bridgeLevel_sign_of_smaller weights positive ω p unit edgeRealLive squareRealLive
        interval i level (fun j hj => prior (weights j) (h_i ▸ hj) j rfl)
  have flips (i : Fin d) := h (weights i) i rfl
  choose bits read using flips
  refine ⟨bits, fun x => ?_⟩
  let g (y : Cube d) := p y * (character bits y : ℂ)
  have same (y : Cube d) (i : Fin d) : g y = g (cubeFlip y i) := by
    unfold g
    rw [read, characterC_flip]
    calc
      _ = (phaseSign (bits i) * phaseSign (bits i)) * (p y * (character bits y : ℂ)) := by
        rw [phaseSign_mul_self, one_mul]
      _ = _ := by ring
  have eq := cubeFunction_eq_of_flips g same x (fun _ => false)
  change p x * (character bits x : ℂ) = p (fun _ => false) * (character bits (fun _ => false) : ℂ) at eq
  rw [characterC_at_zero, mul_one] at eq
  rw [← eq, mul_assoc, characterC_mul_self, mul_one]

end SymPlGH.TwoSorted
