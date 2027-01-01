module

public import SymPlGH.Problem.SignedMomentProfilePublic
public import SymPlGH.Problem.CoherentDiscSamples
public import SymPlGH.Problem.CubeLaurentAmplitudeChart

/-!
# Signed profiles in the original coherent Laurent chart

The original exponent fibres are preserved under a refined coherent
functional. Once the two-sided phase factors lie in the supplied
exact field, its normalized cross and copy labels give the moment
identities on those original fibres.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Boolean (Cube xor)
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.HomogeneousSourceOrientation
open scoped BigOperators Classical

/-- Product of the Ising phase factors at a Boolean displacement. -/
def cubeIsingPhase {d : ℕ} {K : Type} [CommMonoid K] (κ : Fin d → K) (v : Cube d) : K :=
  ∏ j, if v j then κ j else 1

/-- The coherent chart and its two-sided phase factors give the
signed moments on the literal exponent fibres. The common fixed
field contains the imaginary unit and implements conjugation. -/
theorem coherentSignedTwinMoment_profile_of_public_notHard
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
    (κPeriod : ∀ j, κ j ^ (2 * period) = 1)
    (gLPeriod : ∀ x, gL x ^ (2 * period) = 1) (gRPeriod : ∀ x, gR x ^ (2 * period) = 1)
    (factors : ∀ x y, Ψ x y = gL x * gR y * ∏ j, if x j = y j then 1 else κ j)
    (conj : P.field.K →+* P.field.K)
    (conjugates : ∀ k, P.field.complexEmbedding (conj k) = star (P.field.complexEmbedding k))
    (imaginary : P.field.K) (iRead : P.field.complexEmbedding imaginary = Complex.I)
    (notHard : ¬ IsTuringHard P.symmetricBlockPresentation)
    (degree : ℕ) (ref : Cube d) :
    let left := eL.trans (Equiv.prodComm (Fin k₁) (Cube d))
    let E := signedTwinMoment left (fun i => a i * gL (left i).1) degree
    let parity := if degree % 2 = 0 then 2 else 1
    E ref ≠ 0 →
      (∀ s, Complex.normSq (P.field.complexEmbedding (E s)) =
        Complex.normSq (P.field.complexEmbedding (E ref))) ∧
      ∀ (b : J → Multiplicative ℤ) (z : P.field.K), ∃ c : P.field.K, ∀ s : Cube d,
        (∑ v ∈ Finset.univ.filter (fun v => cubeLaurentAmplitude β v = b ∧ cubeIsingPhase κ v ^ 2 = z),
          cubeIsingPhase κ v ^ parity * E (xor s v)) = c * E s := by
  let left := eL.trans (Equiv.prodComm (Fin k₁) (Cube d))
  let right := eR.trans (Equiv.prodComm (Fin k₂) (Cube d))
  let site := fun i => (left i).1
  let E := signedTwinMoment left (fun i => a i * gL (site i)) degree
  let χ := cubeIsingPhase κ
  let parity := if degree % 2 = 0 then 2 else 1
  dsimp only
  intro refLive
  have pPos : 2 * period ≠ 0 := by omega
  have live (x : P.field.K) (h : x ^ (2 * period) = 1) : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow pPos] at h
    exact zero_ne_one h
  have gLive (x : Cube d) : gL x ≠ 0 := live _ (gLPeriod x)
  let H (x y : Cube d) := χ (xor x y)
  have factor (x y : Cube d) : Ψ x y = gL x * gR y * H x y := by
    rw [factors]
    congr 1
    unfold H χ cubeIsingPhase
    apply Finset.prod_congr rfl
    intro j _
    cases hx : x j <;> cases hy : y j <;> simp [PlanarHom.Boolean.xor, hx, hy]
  have hDiag (x : Cube d) : H x x = 1 := by
    simp [H, χ, cubeIsingPhase, PlanarHom.Boolean.xor]
  have read (x y : Cube d) : Ψ x y / Ψ y y = gL x / gL y * H x y := by
    rw [factor x y, factor y y, hDiag, mul_one]
    field_simp [gLive y, live _ (gRPeriod y)]
  have unitPhase (i : Fin l) :
      Complex.normSq (P.field.complexEmbedding (a i * gL (site i))) = 1 := by
    have h : (a i * gL (site i)) ^ (2 * period) = 1 := by
      rw [mul_pow, pow_mul', leftPhase, one_pow, gLPeriod, mul_one]
    have hC : P.field.complexEmbedding (a i * gL (site i)) ^ (2 * period) = 1 := by
      rw [← map_pow, h, map_one]
    rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one hC pPos, one_pow]
  have χZero : χ (fun _ => false) = 1 := by simp [χ, cubeIsingPhase]
  have χLive (v : Cube d) : χ v ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => by cases hv : v j <;>
      simp [live _ (κPeriod j)])
  obtain ⟨ℓ', pos, power, separate, distances⟩ := exists_coherentCubeAmplitudeWeight β ℓ positive
  let B := Set.range (cubeLaurentAmplitude β)
  let : Fintype B := (Set.finite_range (cubeLaurentAmplitude β)).fintype
  let amp (v : Cube d) : B := ⟨cubeLaurentAmplitude β v, Set.mem_range_self v⟩
  have zeroFibre (v : Cube d) : amp v = amp (fun _ => false) ↔ v = (fun _ => false) := by
    exact (Subtype.ext_iff.trans (cubeLaurentAmplitude_zeroFibre β ℓ' pos v))
  let M := coherentCrossCopyTables left right a c Ψ (coherentCoordinateWeights ℓ' β)
  let U : Fin 0 → Fin (l + r) → P.field.K := Fin.elim0
  let : CharZero P.field.K := P.field.charZero
  have profile := signedTwinMoment_profile_of_public_discSamples P.symmetricBlockPresentation
    P.field.planarHomBasis left right (coherentCoordinateWeights ℓ' β)
    (coherentCoordinateWeights_pos ℓ' β pos) amp power separate distances zeroFibre
    a c gL gLive Ψ H χ χZero χLive (fun _ _ => rfl) read period periodPositive
    leftPhase rightPhase phase conj P.field.complexEmbedding.toRatAlgHom conjugates imaginary iRead unitPhase
    degree ref refLive M U (CrossBinaryPolicies 2) emptyPolicies 0 1
    (by simp [PlanarHom.TypedBipartiteContext.crossPolicy])
    (by simp [PlanarHom.TypedBipartiteContext.crossPolicy])
    (fun _ => rfl) (fun _ => rfl)
    (coherentCrossCopyToPublicFiniteQuery P nonzero data eL eR α δ β chart ℓ' pos a c Ψ
      phaseRead period periodPositive leftPhase rightPhase phase) notHard
  dsimp only at profile
  refine ⟨profile.1, fun b z => ?_⟩
  by_cases inRange : b ∈ B
  · obtain ⟨coefficient, equation⟩ := profile.2 (⟨b, inRange⟩ : B) z
    refine ⟨coefficient, fun s => ?_⟩
    convert equation s using 1
    apply Finset.sum_congr
    ·
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => ⟨Subtype.ext h.1, h.2⟩
      · exact fun h => ⟨congrArg Subtype.val h.1, h.2⟩
    · intro v _
      rfl
  · refine ⟨0, fun s => ?_⟩
    rw [zero_mul]
    apply Finset.sum_eq_zero
    intro v hv
    exact (inRange ⟨v, (Finset.mem_filter.mp hv).2.1⟩).elim

end SymPlGH.TwoSorted
