module

public import SymPlGH.Problem.BridgeExactPhaseAvoidance
public import SymPlGH.Problem.BridgeFibreLevel
public import SymPlGH.Problem.CoherentBridgeSample

/-!
# Coherent left-shore character necessity

A nonzero effective moment has constant modulus. Rotate the
coherent disc family so its bridge coefficients have nonzero real
parts, pay the directed readout, and use the exact interval and
level identities to recover a sign character.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube character xor)
open SymPlGH.GHStatement
open scoped BigOperators Classical

private theorem root_normSq {K : Type} [Field K] (embed : K →+* ℂ)
    (x : K) (k : ℕ) (positive : 0 < k) (root : x ^ k = 1) :
    Complex.normSq (embed x) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow, root, map_one]) positive.ne', one_pow]

private theorem oneSquare_pow_reduce {a : ℂ} (square : a ^ 2 = 1) (n : ℕ) :
    a ^ n = a ^ (n % 2) := by
  calc
    _ = a ^ ((n % 2) + 2 * (n / 2)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, square, one_pow, mul_one]

private theorem signedTwinMoment_augment
    {d l : ℕ} {A K : Type} [Fintype A] [Field K]
    (left : Fin l ≃ Cube d × A) (a : Fin l → K) (g sign : Cube d → K)
    (n : ℕ) (x : Cube d) :
    signedTwinMoment left (fun i => a i * (g (left i).1 * sign (left i).1)) (n : ℤ) x =
      signedTwinMoment left (fun i => a i * g (left i).1) (n : ℤ) x * sign x ^ n := by
  unfold signedTwinMoment
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro twin _
  simp [zpow_natCast, mul_pow, mul_assoc]

/-- The coherent character argument only uses the fixed-field fibre
identities and the costed cross and copy roster. -/
theorem character_of_coherentDiscQueries
    {host l r k₁ k₂ d : ℕ} {J : Type} [Fintype J]
    [Nonempty (Fin k₁)] [Nonempty (Fin k₂)]
    (P : SymPlGH.GHStatement.Presentation host) (F : PlanarCounting.Statement.ExactFieldPresentation)
    (left : Fin l ≃ Cube d × Fin k₁) (right : Fin r ≃ Cube d × Fin k₂)
    (β : Fin d → J → Multiplicative ℤ) (ℓ : J → ℤ)
    (positive : ∀ j, 0 < laurentAlongWeight ℓ (β j))
    (a : Fin l → F.K) (c : Fin r → F.K) (Ψ : Cube d → Cube d → F.K)
    (period : ℕ) (periodPositive : 0 < period)
    (leftPhase : ∀ x, a x ^ period = 1) (rightPhase : ∀ y, c y ^ period = 1)
    (phase : ∀ x y, Ψ x y ^ period = 1)
    (κ : Fin d → F.K) (gL gR : Cube d → F.K)
    (κPeriod : ∀ j, κ j ^ (2 * period) = 1) (gLPeriod : ∀ x, gL x ^ (2 * period) = 1)
    (gRPeriod : ∀ x, gR x ^ (2 * period) = 1)
    (factors : ∀ x y, Ψ x y = gL x * gR y * cubeCoordinateProduct κ x y)
    (conj : F.K →+* F.K) (conjugates : ∀ k, F.complexEmbedding (conj k) = star (F.complexEmbedding k))
    (imaginary : F.K) (iRead : F.complexEmbedding imaginary = Complex.I)
    (notHard : ¬ IsTuringHard P)
    (access : CoherentCrossCopyAccess P F left right a c Ψ (coherentCoordinateWeights ℓ β))
    (n : ℕ) (degreePositive : 0 < n)
    (profile : ∀ ref,
      let E := signedTwinMoment left (fun i => a i * gL (left i).1) (n : ℤ)
      E ref ≠ 0 →
        (∀ s, Complex.normSq (F.complexEmbedding (E s)) = Complex.normSq (F.complexEmbedding (E ref))) ∧
        ∀ (b : J → Multiplicative ℤ) (z : F.K), ∃ c : F.K, ∀ s : Cube d,
          (∑ v ∈ Finset.univ.filter
            (fun v => cubeLaurentAmplitude β v = b ∧ cubeIsingPhase κ v ^ 2 = z),
            cubeIsingPhase κ v ^ (if n % 2 = 0 then 2 else 1) * E (xor s v)) = c * E s) :
    let E := signedTwinMoment left (fun i => a i * gL (left i).1) (n : ℤ)
    ∃ bits : Cube d, ∀ x, F.complexEmbedding (E x) =
      F.complexEmbedding (E (fun _ => false)) * (character bits x : ℂ) := by
  let K := F.K
  let embed := F.complexEmbedding.toRatAlgHom
  let E := signedTwinMoment left (fun i => a i * gL (left i).1) (n : ℤ)
  let zero : Cube d := fun _ => false
  change ∃ bits : Cube d, ∀ x, embed (E x) = embed (E zero) * (character bits x : ℂ)
  by_cases absent : ∀ x, E x = 0
  · exact ⟨zero, fun x => by rw [absent x, absent zero, map_zero, zero_mul]⟩
  push Not at absent
  obtain ⟨ref, refLive⟩ := absent
  obtain ⟨modulus, fibres⟩ := profile ref refLive
  have period2 : 0 < 2 * period := Nat.mul_pos (by decide) periodPositive
  have live_of_power (x : K) (k : ℕ) (h : 0 < k) (root : x ^ k = 1) : x ≠ 0 := by
    intro zero
    rw [zero, zero_pow h.ne'] at root
    exact zero_ne_one root
  obtain ⟨κ₀, ε, κ₀Live, signs, phaseSigns, classRepresentative⟩ :=
    exists_tiePhaseRepresentatives β κ (fun j => live_of_power _ _ period2 (κPeriod j))
  let w := coherentCoordinateWeights ℓ β
  let weight (i : Fin d) := n * w i
  have weightPos (i : Fin d) : 0 < weight i :=
    Nat.mul_pos degreePositive (coherentCoordinateWeights_pos ℓ β positive i)
  let η (i : Fin d) := embed (κ₀ i) ^ n
  let tests : Sum (Fin d) (Fin d × Fin d) → ℂ :=
    Sum.elim η (fun ij => η ij.1 * η ij.2)
  let powers : Sum (Fin d) (Fin d × Fin d) → ℕ :=
    Sum.elim weight (fun ij => weight ij.1 + weight ij.2)
  have ηLive (i : Fin d) : η i ≠ 0 := pow_ne_zero _ ((map_ne_zero embed).mpr (κ₀Live i))
  have testsLive (j) : tests j ≠ 0 := by
    cases j with
    | inl i => exact ηLive i
    | inr ij => exact mul_ne_zero (ηLive ij.1) (ηLive ij.2)
  have powersPos (j) : 0 < powers j := by
    cases j with
    | inl i => exact weightPos i
    | inr ij => exact Nat.add_pos_left (weightPos ij.1) _
  obtain ⟨u, uNorm, avoids⟩ := exists_exactUnitPhase_avoiding_realZeros embed.toRingHom imaginary iRead
    tests testsLive powers powersPos
  let ω (j : Fin d) := embed ((κ₀ j * u ^ w j)^n)
  have ωRead (j : Fin d) : ω j = η j * embed u ^ weight j := by
    simp [ω, η, weight, mul_pow, pow_mul, Nat.mul_comm n]
  have realLive (j : Fin d) : (ω j).re ≠ 0 := by
    rw [ωRead]
    exact avoids (.inl j)
  have pairLive (i j : Fin d) : (ω i * ω j).re ≠ 0 := by
    rw [ωRead, ωRead, show η i * embed u ^ weight i * (η j * embed u ^ weight j) =
      η i * η j * embed u ^ (weight i + weight j) by rw [pow_add]; ring]
    exact avoids (.inr (i, j))
  have omegaLive (j : Fin d) : ω j ≠ 0 := fun zero => realLive j (by simp [zero])
  let εPhase := cubeIsingPhase ε
  let a' (i : Fin l) := a i * (gL (left i).1 * εPhase (left i).1)
  let phaseMoment (x : Cube d) := embed (signedTwinMoment left a' (n : ℤ) x)
  have phaseSquare (x : Cube d) : εPhase x ^ 2 = 1 := cubeIsingPhase_sign_sq ε signs x
  have phaseUnit (x : Cube d) : Complex.normSq (embed (εPhase x)) = 1 :=
    root_normSq embed.toRingHom _ _ (by decide) (phaseSquare x)
  have augUnit (i : Fin l) : Complex.normSq (embed (a' i)) = 1 := by
    unfold a'
    simp only [map_mul, map_mul Complex.normSq, phaseUnit]
    have al : Complex.normSq (embed (a i)) = 1 :=
      root_normSq embed.toRingHom _ _ periodPositive (leftPhase i)
    have gl : Complex.normSq (embed (gL (left i).1)) = 1 :=
      root_normSq embed.toRingHom _ _ period2 (gLPeriod (left i).1)
    simp only [al, gl, mul_one]
  have read (x : Cube d) : phaseMoment x = embed (E x) * embed (εPhase x)^n := by
    unfold phaseMoment a'
    rw [signedTwinMoment_augment, map_mul, map_pow]
  have preserves (x : Cube d) : Complex.normSq (phaseMoment x) = Complex.normSq (embed (E x)) := by
    rw [read, map_mul Complex.normSq, map_pow Complex.normSq, phaseUnit, one_pow, mul_one]
  let normalizer := phaseMoment ref
  have cLive : normalizer ≠ 0 := Complex.normSq_pos.mp (by
    change 0 < Complex.normSq (phaseMoment ref)
    rw [preserves]
    exact Complex.normSq_pos.mpr ((map_ne_zero embed).mpr refLive))
  let p (x : Cube d) := phaseMoment x / normalizer
  have normalizes (x : Cube d) : phaseMoment x = normalizer * p x := by
    unfold p
    field_simp
  have unit (x : Cube d) : p x * star (p x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_eq_one]
    change Complex.normSq (phaseMoment x / normalizer) = 1
    have sameSq : Complex.normSq (embed (E x)) = Complex.normSq (embed (E ref)) := modulus x
    rw [map_div₀ Complex.normSq, preserves, sameSq]
    change Complex.normSq (embed (E ref)) / Complex.normSq (phaseMoment ref) = 1
    rw [preserves]
    exact div_self (Complex.normSq_pos.mpr ((map_ne_zero embed).mpr refLive)).ne'
  have paid (t : ℝ) (member : t ∈ Set.range coherentRealSample) :
      Nonempty (PaidConjugateBridgeSample (r := r) P
        F.planarHomBasis left a' n weight ω embed t) :=
    ⟨paidConjugateBridgeSampleOfCoherentQueries P F left right w a c Ψ
      period periodPositive leftPhase rightPhase phase gL gR
      (fun x => live_of_power _ _ period2 (gLPeriod x))
      (fun x => live_of_power _ _ period2 (gRPeriod x)) κ κ₀ ε signs phaseSigns factors access
      n u uNorm t member⟩
  have classified := conjugateBridgeNormPolynomial_classifiedSamples_of_public_notHard (r := r)
    P F.planarHomBasis left a' n weight weightPos ω omegaLive
    embed conj conjugates
    (fun j => (map_ne_zero embed).mp (Complex.normSq_pos.mp (by rw [augUnit]; exact zero_lt_one)))
    augUnit p unit normalizer cLive normalizes (Set.range coherentRealSample)
    coherentRealSample_infinite paid notHard
  have interval := bridgeRelativeNormPolynomial_interval_of_samples weight weightPos ω omegaLive p unit classified
  have levels := bridgeLevelIdentities_of_coherentMomentFibres embed.toRingHom β ℓ positive κ κ₀ ε κ₀Live
    signs phaseSigns classRepresentative n degreePositive E p normalizer cLive
    (fun x => (read x).symm.trans (normalizes x)) fibres
  obtain ⟨bits, shape⟩ := character_of_bridgeLevelIdentities weight weightPos ω p unit realLive
    (fun i j _ _ => pairLive i j) interval levels
  obtain ⟨signBits, signForm⟩ := cubeIsingPhase_sign_complexCharacter embed.toRingHom ε signs
  let tail := if n % 2 = 0 then zero else signBits
  have signSquared (x : Cube d) : embed (εPhase x) ^ 2 = 1 := by
    rw [← map_pow, phaseSquare x, map_one]
  have signPower (x : Cube d) : embed (εPhase x) ^ n = (character tail x : ℂ) := by
    rw [oneSquare_pow_reduce (signSquared x)]
    by_cases even : n % 2 = 0
    · simp [even, tail, zero]
    · have odd : n % 2 = 1 := by omega
      rw [odd, pow_one]
      exact (signForm x).trans (by unfold tail; rw [ite_eq_right even])
  have zeroPhase : embed (εPhase zero) = 1 := by simp [εPhase, cubeIsingPhase, zero]
  refine ⟨xor bits tail, fun x => ?_⟩
  have eq : embed (E x) * embed (εPhase x)^n = embed (E zero) * (character bits x : ℂ) := by
    rw [← read x, normalizes x, shape, ← mul_assoc, ← normalizes zero, read zero, zeroPhase,
      one_pow, mul_one]
  have result := congrArg (fun y : ℂ => y * embed (εPhase x)^n) eq
  change (embed (E x) * embed (εPhase x)^n) * embed (εPhase x)^n =
    (embed (E zero) * (character bits x : ℂ)) * embed (εPhase x)^n at result
  rw [mul_assoc, ← mul_pow, ← pow_two, signSquared, one_pow, mul_one,
    mul_assoc, signPower, ← Complex.ofReal_mul, PlanarHom.Boolean.character_mul] at result
  exact result


/-- In a coherent grid with nonzero coordinate exponents, public
nonhardness forces each positive-degree left moment to be zero or a
scalar times a sign character. -/
theorem coherentSignedTwinMoment_character_of_public_notHard
    {l r k₁ k₂ d : ℕ} {J : Type} [Fintype J]
    [Nonempty (Fin k₁)] [Nonempty (Fin k₂)]
    (P : Presentation l r) (nonzero : ∀ x y, P.block x y ≠ 0)
    (data : CrossGeneratorData P J)
    (eL : Fin l ≃ Fin k₁ × Cube d) (eR : Fin r ≃ Fin k₂ × Cube d)
    (α : Fin k₁ → J → Multiplicative ℤ) (δ : Fin k₂ → J → Multiplicative ℤ)
    (β : Fin d → J → Multiplicative ℤ)
    (chart : ∀ x y, data.exponent (crossEntryGroup P nonzero x y) =
      α (eL x).1 * δ (eR y).1 * ∏ j, if (eL x).2 j = (eR y).2 j then 1 else β j)
    (ℓ : J → ℤ) (positive : ∀ j, 0 < laurentAlongWeight ℓ (β j))
    (a : Fin l → P.field.K) (c : Fin r → P.field.K) (Ψ : Cube d → Cube d → P.field.K)
    (phaseRead : ∀ x y, crossGeneratorPhase P nonzero data x y = a x * c y * Ψ (eL x).2 (eR y).2)
    (period : ℕ) (periodPositive : 0 < period)
    (leftPhase : ∀ x, a x ^ period = 1) (rightPhase : ∀ y, c y ^ period = 1)
    (phase : ∀ x y, Ψ x y ^ period = 1)
    (κ : Fin d → P.field.K) (gL gR : Cube d → P.field.K)
    (κPeriod : ∀ j, κ j ^ (2 * period) = 1) (gLPeriod : ∀ x, gL x ^ (2 * period) = 1)
    (gRPeriod : ∀ x, gR x ^ (2 * period) = 1)
    (factors : ∀ x y, Ψ x y = gL x * gR y * ∏ j, if x j = y j then 1 else κ j)
    (conj : P.field.K →+* P.field.K)
    (conjugates : ∀ k, P.field.complexEmbedding (conj k) = star (P.field.complexEmbedding k))
    (imaginary : P.field.K) (iRead : P.field.complexEmbedding imaginary = Complex.I)
    (notHard : ¬ IsTuringHard P.symmetricBlockPresentation)
    (n : ℕ) (degreePositive : 0 < n) :
    let left := eL.trans (Equiv.prodComm (Fin k₁) (Cube d))
    let E := signedTwinMoment left (fun i => a i * gL (left i).1) (n : ℤ)
    ∃ bits : Cube d, ∀ x, P.field.complexEmbedding (E x) =
      P.field.complexEmbedding (E (fun _ => false)) * (character bits x : ℂ) := by
  let left := eL.trans (Equiv.prodComm (Fin k₁) (Cube d))
  let right := eR.trans (Equiv.prodComm (Fin k₂) (Cube d))
  have access : CoherentCrossCopyAccess P.symmetricBlockPresentation P.field left right a c Ψ
      (coherentCoordinateWeights ℓ β) :=
    coherentCrossCopyToPublicFiniteQuery P nonzero data eL eR α δ β chart ℓ positive a c Ψ
      phaseRead period periodPositive leftPhase rightPhase phase
  exact character_of_coherentDiscQueries P.symmetricBlockPresentation P.field left right β ℓ positive
    a c Ψ period periodPositive leftPhase rightPhase phase κ gL gR κPeriod gLPeriod gRPeriod
    factors conj conjugates imaginary iRead notHard access n degreePositive
    (coherentSignedTwinMoment_profile_of_public_notHard P nonzero data eL eR α δ β chart ℓ positive
      a c Ψ phaseRead period periodPositive leftPhase rightPhase phase κ gL gR κPeriod
      gLPeriod gRPeriod factors conj conjugates imaginary iRead notHard n)

end SymPlGH.TwoSorted
