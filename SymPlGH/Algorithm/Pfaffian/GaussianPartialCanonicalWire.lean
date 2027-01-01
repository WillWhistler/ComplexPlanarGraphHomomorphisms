module

public import SymPlGH.Algorithm.Pfaffian.GaussianCanonicalFockMaskExpansion

/-!
# Canonical cups on physical modes with forced auxiliary modes

An augmented bordered matrix has ordinary physical wire modes plus
auxiliary modes, but cups connect only the physical modes. We use the
canonical-cup Pfaffian expansion on the combined even mode
space, assigning zero cup weight to every auxiliary pair. Every
nonzero mask term then leaves all auxiliary modes in its principal
Pfaffian. This is an exact finite algebraic reduction; it does not
construct an instance packet or decide the global Koszul sign.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- Physical pairs carry the supplied cup weights. The final
`auxiliaryPairs` canonical pairs have no cup. -/
def partialCanonicalWireWeight
    {K : Type} [Zero K]
    {physicalPairs auxiliaryPairs : ℕ}
    (weight : Fin physicalPairs → K) :
    Fin (physicalPairs + auxiliaryPairs) → K :=
  Fin.addCases weight (fun _ => 0)

/-- The partial canonical wire weight agrees with the weight on the physical pairs. -/
@[simp] theorem partialCanonicalWireWeight_physical
    {K : Type} [Zero K]
    {physicalPairs auxiliaryPairs : ℕ}
    (weight : Fin physicalPairs → K)
    (pair : Fin physicalPairs) :
    partialCanonicalWireWeight
      (auxiliaryPairs := auxiliaryPairs) weight
      (Fin.castAdd auxiliaryPairs pair) = weight pair := by
  simp [partialCanonicalWireWeight]

/-- The partial canonical wire weight vanishes on the auxiliary pairs. -/
@[simp] theorem partialCanonicalWireWeight_auxiliary
    {K : Type} [Zero K]
    {physicalPairs auxiliaryPairs : ℕ}
    (weight : Fin physicalPairs → K)
    (pair : Fin auxiliaryPairs) :
    partialCanonicalWireWeight weight
      (Fin.natAdd physicalPairs pair) = 0 := by
  simp [partialCanonicalWireWeight]

/-- A selected zero-weight auxiliary cup kills that whole mask
monomial, independently of the augmented matrix. -/
theorem partialCanonicalWireMaskProduct_zero_of_auxiliary
    {K : Type} [CommMonoidWithZero K]
    {physicalPairs auxiliaryPairs : ℕ}
    (weight : Fin physicalPairs → K)
    (mask : Finset (Fin (physicalPairs + auxiliaryPairs)))
    (aux : Fin auxiliaryPairs)
    (haux : Fin.natAdd physicalPairs aux ∈ mask) :
    (∏ pair ∈ mask,
      partialCanonicalWireWeight weight pair) = 0 := by
  rw [Finset.prod_eq_zero haux]
  simp

/-- An auxiliary-free cup mask cannot remove an auxiliary mode
from the complementary principal matrix. -/
theorem auxiliaryMode_mem_canonicalFockModesOutsideMask
    {physicalPairs auxiliaryPairs : ℕ}
    (mask : Finset (Fin (physicalPairs + auxiliaryPairs)))
    (haux : ∀ aux : Fin auxiliaryPairs,
      Fin.natAdd physicalPairs aux ∉ mask)
    (mode : Fin (2 * (physicalPairs + auxiliaryPairs)))
    (hmode : physicalPairs ≤ (canonicalPairIndex mode).val) :
    mode ∈ canonicalFockModesOutsideMask mask := by
  simp only [canonicalFockModesOutsideMask,
    Finset.mem_filter, Finset.mem_univ, true_and]
  intro hmem
  generalize hpair : canonicalPairIndex mode = pair at hmode hmem
  cases pair using Fin.addCases with
  | left pair =>
      have hlt : (Fin.castAdd auxiliaryPairs pair).val <
          physicalPairs := by
        simpa only [Fin.val_castAdd] using pair.isLt
      exact (Nat.not_lt_of_ge hmode) hlt
  | right aux =>
      exact haux aux hmem

/-- Pfaffian expansion with physical canonical cups and forced
auxiliary modes. The summation domain explicitly excludes every
auxiliary cup; each complementary principal matrix therefore keeps
all auxiliary modes. -/
theorem pfaffian_add_partialCanonicalWire_eq_forcedAuxSum
    {K : Type} [Field K] [CharZero K]
    {physicalPairs auxiliaryPairs : ℕ}
    (matrix : Matrix
      (Fin (2 * (physicalPairs + auxiliaryPairs)))
      (Fin (2 * (physicalPairs + auxiliaryPairs))) K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (weight : Fin physicalPairs → K) :
    pfaffian (matrix +
      canonicalWireMatrix (physicalPairs + auxiliaryPairs)
        (partialCanonicalWireWeight weight)) =
      ∑ mask ∈ (Finset.univ.filter
        (fun mask : Finset (Fin
          (physicalPairs + auxiliaryPairs)) =>
          ∀ aux : Fin auxiliaryPairs,
            Fin.natAdd physicalPairs aux ∉ mask)),
        (∏ pair ∈ mask,
          partialCanonicalWireWeight weight pair) *
          pfaffian (SymPlGH.Core.Gaussian.occupiedQuadratic
            matrix (canonicalFockModesOutsideMask mask)) := by
  rw [pfaffian_add_canonicalWire_eq_fockPrincipalSum
    matrix hskew (partialCanonicalWireWeight weight)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro mask _
  by_cases haux : ∀ aux : Fin auxiliaryPairs,
      Fin.natAdd physicalPairs aux ∉ mask
  · simp [haux]
  · have hex : ∃ aux : Fin auxiliaryPairs,
        Fin.natAdd physicalPairs aux ∈ mask := by
      push Not at haux
      exact haux
    obtain ⟨aux, hmem⟩ := hex
    rw [ite_eq_right haux,
      partialCanonicalWireMaskProduct_zero_of_auxiliary
        weight mask aux hmem]
    simp

end SymPlGH.Algorithm.Pfaffian.Gaussian
