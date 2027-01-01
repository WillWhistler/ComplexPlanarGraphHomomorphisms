module

public import SymPlGH.Algorithm.Pfaffian.GaussianSelectionPerfectIff
public import SymPlGH.Algorithm.Pfaffian.MatchingGeometryCongruence

/-!
# Canonical-cup Pfaffian as a sum of local complement matchings

The canonical-cup Pfaffian is reindexed by wire masks and local
perfect matchings on the complementary modes. Each term has the
intrinsic combined matching sign, the selected local-edge product,
and the selected cup-weight product. The remaining global Berezin
step identifies the inner signed local sum with Fock coefficients and
their public Koszul sign, with the correct mode-order phase.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

/-- The summand of the canonical-cup Pfaffian expansion for a wire mask and a local matching on its
    complement. -/
noncomputable def canonicalLocalMatchingSummand
    {K : Type} [Field K]
    {m localCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (weight : Fin m → K)
    (wireMask : Finset (Fin m))
    (matchRows : {rows : Finset (Fin localCount) //
      LocalMatchingOnMask localEdges rows wireMask}) : K :=
  let selected :=
    assembleGaussianSelection matchRows.val wireMask
  let hperfect :=
    localMatching_implies_perfectSelection_assemble
      localEdges weight matchRows.val wireMask matchRows.property
  ((matchingSetSign
    (combinedGaussianEdges localEdges
      (canonicalWireEdgeFamily m weight))
    selected hperfect : ℤ) : K) *
    (∏ row ∈ matchRows.val, (localEdges row).weight) *
    (∏ pair ∈ wireMask, weight pair)

/-- The Pfaffian of the local matrix plus the canonical wire matrix is the sum, over wire masks and
    local matchings of the complementary modes, of the matching summands. -/
theorem pfaffian_local_add_canonicalWire_eq_localMatchingSum
    {K : Type} [Field K] [CharZero K]
    {m localCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (weight : Fin m → K) :
    pfaffian
      (skewAdjacency localEdges +
        canonicalWireMatrix m weight) =
      ∑ wireMask : Finset (Fin m),
        ∑ matchRows : {rows : Finset (Fin localCount) //
            LocalMatchingOnMask localEdges rows wireMask},
          canonicalLocalMatchingSummand
            localEdges weight wireMask matchRows := by
  rw [← skewAdjacency_canonicalWireEdgeFamily,
    pfaffian_local_add_wire_eq_signedSelections]
  let combined := combinedGaussianEdges localEdges
    (canonicalWireEdgeFamily m weight)
  let equivalent := perfectSelectionEquivLocalMatching
    localEdges weight
  let f : {selected : Finset (Fin (localCount + m)) //
        IsPerfectSelection combined selected} → K :=
    fun selected =>
      ((matchingSetSign combined selected.val
        selected.property : ℤ) : K) *
      ∏ edge ∈ selected.val, (combined edge).weight
  let g : (Σ wireMask : Finset (Fin m),
      {rows : Finset (Fin localCount) //
        LocalMatchingOnMask localEdges rows wireMask}) → K :=
    fun packet => canonicalLocalMatchingSummand
      localEdges weight packet.1 packet.2
  have hterm (selected : {selected : Finset (Fin (localCount + m)) //
        IsPerfectSelection combined selected}) :
      f selected = g (equivalent selected) := by
    have hsplit := selectedCanonicalWireWeight_prod
      localEdges weight selected.val
    rw [selectedLocalWeight_eq_product,
      selectedCanonicalWireWeight_eq_maskProduct] at hsplit
    have hassemble := assembleGaussianSelection_projections
      selected.val
    dsimp [f, g, equivalent,
      perfectSelectionEquivLocalMatching,
      canonicalLocalMatchingSummand]
    simp only [hassemble]
    rw [hsplit]
    ring
  have hsum := Fintype.sum_equiv equivalent f g hterm
  rw [Fintype.sum_sigma] at hsum
  simpa only [f, g, combined] using hsum

/-- The signed coefficient for one wire mask, before multiplying its
canonical cup weights. This is the precise local combinatorial value
that must be matched with the Fock coefficient for that occupation. -/
noncomputable def canonicalLocalMatchingCoefficient
    {K : Type} [Field K]
    {m localCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (weight : Fin m → K)
    (wireMask : Finset (Fin m)) : K :=
  ∑ matchRows : {rows : Finset (Fin localCount) //
      LocalMatchingOnMask localEdges rows wireMask},
    let selected :=
      assembleGaussianSelection matchRows.val wireMask
    let hperfect :=
      localMatching_implies_perfectSelection_assemble
        localEdges weight matchRows.val wireMask matchRows.property
    ((matchingSetSign
      (combinedGaussianEdges localEdges
        (canonicalWireEdgeFamily m weight))
      selected hperfect : ℤ) : K) *
      (∏ row ∈ matchRows.val, (localEdges row).weight)

/-- The mask coefficient is independent of the canonical cup weights:
its selected-edge sign uses only edge sources and targets. -/
theorem canonicalLocalMatchingCoefficient_weight_independent
    {K : Type} [Field K]
    {m localCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (firstWeight secondWeight : Fin m → K)
    (wireMask : Finset (Fin m)) :
    canonicalLocalMatchingCoefficient
        localEdges firstWeight wireMask =
      canonicalLocalMatchingCoefficient
        localEdges secondWeight wireMask := by
  let first := combinedGaussianEdges localEdges
    (canonicalWireEdgeFamily m firstWeight)
  let second := combinedGaussianEdges localEdges
    (canonicalWireEdgeFamily m secondWeight)
  have hsource : ∀ row, (first row).source = (second row).source := by
    intro row
    induction row using Fin.addCases <;>
      simp [first, second, combinedGaussianEdges,
        canonicalWireEdgeFamily]
  have htarget : ∀ row, (first row).target = (second row).target := by
    intro row
    induction row using Fin.addCases <;>
      simp [first, second, combinedGaussianEdges,
        canonicalWireEdgeFamily]
  unfold canonicalLocalMatchingCoefficient
  apply Finset.sum_congr rfl
  intro matchRows _
  have hperfect := localMatching_implies_perfectSelection_assemble
    localEdges firstWeight matchRows.val wireMask matchRows.property
  have hsign := matchingSetSign_congr_geometry
    first second hsource htarget
    (assembleGaussianSelection matchRows.val wireMask) hperfect
  have hsignK := congrArg (fun z : ℤ => (z : K)) hsign
  dsimp [first, second] at hsignK
  simpa only using congrArg
    (fun z : K => z *
      (∏ row ∈ matchRows.val, (localEdges row).weight)) hsignK

/-- The canonical-cup Pfaffian is a polynomial in the cup weights,
with one signed local perfect-matching coefficient per mask. -/
theorem pfaffian_local_add_canonicalWire_eq_coefficientSum
    {K : Type} [Field K] [CharZero K]
    {m localCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (weight : Fin m → K) :
    pfaffian
      (skewAdjacency localEdges +
        canonicalWireMatrix m weight) =
      ∑ wireMask : Finset (Fin m),
        (∏ pair ∈ wireMask, weight pair) *
          canonicalLocalMatchingCoefficient
            localEdges weight wireMask := by
  rw [pfaffian_local_add_canonicalWire_eq_localMatchingSum]
  apply Finset.sum_congr rfl
  intro wireMask _
  rw [canonicalLocalMatchingCoefficient,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro matchRows _
  dsimp [canonicalLocalMatchingSummand]
  ring

/-- A coefficient defined with unit structural cup weights. The
previous theorem shows this value is intrinsic to local edge geometry
and its selected matching signs. -/
noncomputable def canonicalLocalMatchingIntrinsicCoefficient
    {K : Type} [Field K]
    {m localCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (wireMask : Finset (Fin m)) : K :=
  canonicalLocalMatchingCoefficient
    localEdges (fun _ => 1) wireMask

/-- Exact polynomial expansion in independently variable canonical
cup weights. The coefficients do not depend on those weights. -/
theorem pfaffian_local_add_canonicalWire_eq_intrinsicCoefficientSum
    {K : Type} [Field K] [CharZero K]
    {m localCount : ℕ}
    (localEdges : Fin localCount → Edge K (2 * m))
    (weight : Fin m → K) :
    pfaffian
      (skewAdjacency localEdges +
        canonicalWireMatrix m weight) =
      ∑ wireMask : Finset (Fin m),
        (∏ pair ∈ wireMask, weight pair) *
          canonicalLocalMatchingIntrinsicCoefficient
            localEdges wireMask := by
  rw [pfaffian_local_add_canonicalWire_eq_coefficientSum]
  apply Finset.sum_congr rfl
  intro wireMask _
  rw [canonicalLocalMatchingIntrinsicCoefficient,
    canonicalLocalMatchingCoefficient_weight_independent
      localEdges weight (fun _ => 1) wireMask]

end SymPlGH.Algorithm.Pfaffian.Gaussian
