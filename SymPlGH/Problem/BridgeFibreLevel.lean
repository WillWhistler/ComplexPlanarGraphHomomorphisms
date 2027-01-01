module

public import SymPlGH.Problem.ConjugateBridgeCharacter
public import SymPlGH.Problem.GridSignNormalization

/-!
# Extracting a coordinate class from a moment fibre

A displacement with the same positive weight as a coordinate is
either a unit displacement or is supported entirely on lighter
coordinates. A common nonzero coefficient on the unit displacements
therefore gives the required level identity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube unitBit xor character)
open scoped BigOperators Classical

variable {d : ℕ} {J : Type} [Fintype J]

def activeBits (v : Cube d) : Finset (Fin d) :=
  Finset.univ.filter (fun i => v i = true)

@[simp] theorem mem_activeBits (v : Cube d) (i : Fin d) :
    i ∈ activeBits v ↔ v i = true := by simp [activeBits]

private theorem activeBits_unitBit (i : Fin d) : activeBits (unitBit i) = {i} := by
  ext j
  simp [unitBit]

private theorem unitBit_injective : Function.Injective (unitBit (d := d)) := by
  intro i j eq
  by_contra ne
  have atI := congrFun eq i
  simp [unitBit, ne] at atI

private theorem activeBits_sum_eq_weight (β : Fin d → J → Multiplicative ℤ)
    (ℓ : J → ℤ) (positive : ∀ i, 0 < laurentAlongWeight ℓ (β i)) (i : Fin d) (v : Cube d)
    (fibre : cubeLaurentAmplitude β v = cubeLaurentAmplitude β (unitBit i)) :
    (∑ j ∈ activeBits v, coherentCoordinateWeights ℓ β j) = coherentCoordinateWeights ℓ β i := by
  have h := congrArg (laurentAlongWeight ℓ) fibre
  have read (x : Cube d) :
      laurentAlongWeight ℓ (cubeLaurentAmplitude β x) =
        ((∑ j ∈ activeBits x, coherentCoordinateWeights ℓ β j : ℕ) : ℤ) := by
    rw [laurentAlongWeight_cubeAmplitude, Nat.cast_sum, activeBits, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    cases x j <;> simp [coherentCoordinateWeights, (positive j).le]
  rw [read, read, activeBits_unitBit, Finset.sum_singleton] at h
  exact_mod_cast h

/-- Separate the unit displacements from the rest of a fixed
positive-weight fibre and divide by their common coefficient. -/
private def bridgeLevelIdentityOfWeightedFibre (weights : Fin d → ℕ)
    (positive : ∀ j, 0 < weights j) (p : Cube d → ℂ) (i : Fin d)
    (fibre : Finset (Cube d)) (contains : unitBit i ∈ fibre)
    (totalWeight : ∀ v ∈ fibre, (∑ j ∈ activeBits v, weights j) = weights i)
    (coefficients : Cube d → ℂ) (c : ℂ) (live : c ≠ 0)
    (constant : ∀ j, unitBit j ∈ fibre → coefficients (unitBit j) = c)
    (z : ℂ) (moment : ∀ x, (∑ v ∈ fibre, coefficients v * p (xor x v)) = z * p x) :
    BridgeLevelIdentity weights p i := by
  let members := Finset.univ.filter (fun j : Fin d => unitBit j ∈ fibre)
  let units := members.map ⟨unitBit, unitBit_injective⟩
  have subset : units ⊆ fibre := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
    exact (Finset.mem_filter.mp hj).2
  have tied (j : Fin d) (mem : j ∈ members) : weights j = weights i := by
    have h := totalWeight (unitBit j) (Finset.mem_filter.mp mem).2
    rwa [activeBits_unitBit, Finset.sum_singleton] at h
  have supported (v : Cube d) (mem : v ∈ fibre \ units) (j : Fin d) (on : v j = true) :
      weights j < weights i := by
    have jmem : j ∈ activeBits v := (mem_activeBits _ _).mpr on
    have read := totalWeight v (Finset.mem_sdiff.mp mem).1
    have split := Finset.sum_erase_add (activeBits v) weights jmem
    rw [read] at split
    by_contra! notSmall
    have rest : (∑ k ∈ (activeBits v).erase j, weights k) = 0 := by omega
    have eq : v = unitBit j := by
      funext k
      by_cases same : k = j
      · simpa [same, unitBit] using on
      · have no : v k ≠ true := by
          intro yes
          exact (positive k).ne' ((Finset.sum_eq_zero_iff.mp rest) k
            (Finset.mem_erase.mpr ⟨same, (mem_activeBits _ _).mpr yes⟩))
        cases hk : v k <;> simp [unitBit, same, hk] at no ⊢
    apply (Finset.mem_sdiff.mp mem).2
    rw [eq]
    exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, eq ▸ (Finset.mem_sdiff.mp mem).1⟩, rfl⟩
  refine ⟨members, Finset.mem_filter.mpr ⟨Finset.mem_univ _, contains⟩, tied,
    fibre \ units, supported, fun v => coefficients v / c, z / c, fun x => ?_⟩
  apply mul_left_cancel₀ live
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have unitRead :
      (∑ j ∈ members, c * p (cubeFlip x j)) =
        ∑ v ∈ units, coefficients v * p (xor x v) := by
    unfold units
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j hj
    change c * p (cubeFlip x j) = coefficients (unitBit j) * p (xor x (unitBit j))
    rw [show coefficients (unitBit j) = c from constant j (Finset.mem_filter.mp hj).2]
    rfl
  have lowerRead :
      (∑ v ∈ fibre \ units, c * (coefficients v / c * p (xor x v))) =
        ∑ v ∈ fibre \ units, coefficients v * p (xor x v) := by
    apply Finset.sum_congr rfl
    intro v _
    field_simp
  rw [unitRead, lowerRead, add_comm, Finset.sum_sdiff subset, moment]
  field_simp

omit [Fintype J] in
private theorem cubeLaurentAmplitude_unitBit (β : Fin d → J → Multiplicative ℤ) (i : Fin d) :
    cubeLaurentAmplitude β (unitBit i) = β i := by
  unfold cubeLaurentAmplitude
  rw [Finset.prod_eq_single i]
  · simp [unitBit]
  · intro j _ hj
    simp [unitBit, hj]
  · simp

/-- The original amplitude and squared phase equations give the
bridge level identities after the class signs enter the profile.
The directed edge power multiplies each coordinate weight by (n). -/
theorem bridgeLevelIdentities_of_coherentMomentFibres {K : Type} [Field K]
    (embed : K →+* ℂ) (β : Fin d → J → Multiplicative ℤ)
    (ℓ : J → ℤ) (positive : ∀ j, 0 < laurentAlongWeight ℓ (β j))
    (κ κ₀ ε : Fin d → K) (representativeLive : ∀ j, κ₀ j ≠ 0)
    (signs : ∀ j, ε j ^ 2 = 1) (phaseSigns : ∀ j, κ j = ε j * κ₀ j)
    (classRepresentative : ∀ i j, β i = β j → κ i ^ 2 = κ j ^ 2 → κ₀ i = κ₀ j)
    (n : ℕ) (degreePositive : 0 < n) (E : Cube d → K) (p : Cube d → ℂ)
    (normalizer : ℂ) (normalizerLive : normalizer ≠ 0)
    (normalizes : ∀ x, embed (E x) * embed (cubeIsingPhase ε x) ^ n = normalizer * p x)
    (moment : ∀ (b : J → Multiplicative ℤ) (z : K), ∃ c : K, ∀ x,
      (∑ v ∈ Finset.univ.filter (fun v => cubeLaurentAmplitude β v = b ∧ cubeIsingPhase κ v ^ 2 = z),
        cubeIsingPhase κ v ^ (if n % 2 = 0 then 2 else 1) * E (xor x v)) = c * E x) :
    ∀ i, Nonempty (BridgeLevelIdentity (fun j => n * coherentCoordinateWeights ℓ β j) p i) := by
  intro i
  let weight (j : Fin d) := n * coherentCoordinateWeights ℓ β j
  let R := cubeIsingPhase ε
  let parity := if n % 2 = 0 then 2 else 1
  let coeff (v : Cube d) := embed (cubeIsingPhase κ v ^ parity) * embed (R v) ^ n
  let fibre := Finset.univ.filter (fun v =>
    cubeLaurentAmplitude β v = cubeLaurentAmplitude β (unitBit i) ∧
      cubeIsingPhase κ v ^ 2 = κ i ^ 2)
  have mem (v : Cube d) : v ∈ fibre ↔
      cubeLaurentAmplitude β v = cubeLaurentAmplitude β (unitBit i) ∧
        cubeIsingPhase κ v ^ 2 = κ i ^ 2 := by simp [fibre]
  have live (j : Fin d) : 0 < weight j :=
    Nat.mul_pos degreePositive (coherentCoordinateWeights_pos ℓ β positive j)
  have contains : unitBit i ∈ fibre := (mem _).mpr ⟨rfl, by rw [cubeIsingPhase_unitBit]⟩
  have total (v : Cube d) (hv : v ∈ fibre) : (∑ j ∈ activeBits v, weight j) = weight i := by
    unfold weight
    rw [← Finset.mul_sum, activeBits_sum_eq_weight β ℓ positive i v ((mem _).mp hv).1]
  have repeatSign (j : Fin d) : ε j ^ (parity + n) = 1 := by
    have even : parity + n = 2 * ((parity + n) / 2) := by
      by_cases rem : n % 2 = 0 <;> simp only [parity, rem, ite_true, ite_false] <;> omega
    rw [even, pow_mul, signs, one_pow]
  have common (j : Fin d) (hj : unitBit j ∈ fibre) :
      coeff (unitBit j) = embed (κ₀ i ^ parity) := by
    obtain ⟨b, z⟩ := (mem _).mp hj
    rw [cubeLaurentAmplitude_unitBit, cubeLaurentAmplitude_unitBit] at b
    rw [cubeIsingPhase_unitBit] at z
    have same := classRepresentative j i b z
    unfold coeff R
    rw [cubeIsingPhase_unitBit, cubeIsingPhase_unitBit, phaseSigns j]
    calc
      _ = embed (ε j ^ (parity + n) * κ₀ j ^ parity) := by
        simp only [map_mul, map_pow, mul_pow, pow_add]
        ring
      _ = _ := by rw [repeatSign, one_mul, same]
  obtain ⟨z, hz⟩ := moment (cubeLaurentAmplitude β (unitBit i)) (κ i ^ 2)
  refine ⟨bridgeLevelIdentityOfWeightedFibre weight live p i fibre contains total coeff _
    ((map_ne_zero embed).mpr (pow_ne_zero _ (representativeLive i))) common (embed z) fun x => ?_⟩
  have read := congrArg embed (hz x)
  simp only [map_sum, map_mul] at read
  change (∑ v ∈ fibre, embed (cubeIsingPhase κ v ^ parity) * embed (E (xor x v))) =
    embed z * embed (E x) at read
  have multiplier (v : Cube d) : embed (R v) ^ n * embed (R v) ^ n = 1 := by
    rw [← mul_pow, ← pow_two, ← map_pow, cubeIsingPhase_sign_sq ε signs, map_one, one_pow]
  apply mul_left_cancel₀ normalizerLive
  calc
    _ = embed (R x) ^ n *
        ∑ v ∈ fibre, embed (cubeIsingPhase κ v ^ parity) * embed (E (xor x v)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      calc
        _ = coeff v * (embed (E (xor x v)) * embed (R (xor x v)) ^ n) := by
          rw [normalizes]
          ring
        _ = _ := by
          change coeff v * (embed (E (xor x v)) * embed (cubeIsingPhase ε (xor x v)) ^ n) = _
          rw [cubeIsingPhase_sign_xor ε signs, map_mul, mul_pow]
          unfold coeff
          calc
            _ = (embed (R v) ^ n * embed (R v) ^ n) *
                (embed (R x) ^ n * (embed (cubeIsingPhase κ v ^ parity) * embed (E (xor x v)))) := by
              ring
            _ = _ := by rw [multiplier, one_mul]
    _ = embed z * (embed (E x) * embed (R x) ^ n) := by
      rw [read]
      ring
    _ = normalizer * (embed z * p x) := by
      change embed z * (embed (E x) * embed (cubeIsingPhase ε x)^n) = _
      rw [normalizes]
      ring

end SymPlGH.TwoSorted
