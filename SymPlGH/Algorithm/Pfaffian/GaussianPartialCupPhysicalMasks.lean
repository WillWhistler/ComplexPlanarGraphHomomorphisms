module

public import SymPlGH.Algorithm.Pfaffian.GaussianPartialCanonicalWire

/-!
# Reindexing partial-cup masks by physical wire pairs

After zero-weight auxiliary cups have been discarded, the remaining
cup masks are precisely the images of physical wire-pair masks. This
gives a finite Pfaffian expansion indexed by the actual wire masks,
with every auxiliary mode forced into each local principal matrix.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- Embed a mask of physical wire pairs into the combined physical
and auxiliary canonical-pair index. -/
def physicalMaskEmbedding
    {physicalPairs auxiliaryPairs : ℕ}
    (mask : Finset (Fin physicalPairs)) :
    Finset (Fin (physicalPairs + auxiliaryPairs)) :=
  mask.map ⟨Fin.castAdd auxiliaryPairs,
    Fin.castAdd_injective physicalPairs auxiliaryPairs⟩

/-- A physical pair lies in the embedded mask exactly when it lies in the physical mask. -/
@[simp] theorem mem_physicalMaskEmbedding_physical
    {physicalPairs auxiliaryPairs : ℕ}
    (mask : Finset (Fin physicalPairs))
    (pair : Fin physicalPairs) :
    Fin.castAdd auxiliaryPairs pair ∈
      physicalMaskEmbedding (auxiliaryPairs := auxiliaryPairs) mask ↔
      pair ∈ mask := by
  simp [physicalMaskEmbedding]

/-- The embedding of a physical pair mask contains no auxiliary pair. -/
@[simp] theorem not_mem_physicalMaskEmbedding_auxiliary
    {physicalPairs auxiliaryPairs : ℕ}
    (mask : Finset (Fin physicalPairs))
    (aux : Fin auxiliaryPairs) :
    Fin.natAdd physicalPairs aux ∉
      physicalMaskEmbedding mask := by
  intro hmem
  obtain ⟨pair, _, heq⟩ := Finset.mem_map.mp hmem
  have hv := congrArg Fin.val heq
  simp only [Fin.val_natAdd] at hv
  have hlt := pair.isLt
  change pair.val = physicalPairs + aux.val at hv
  omega

/-- The auxiliary-free masks are exactly the images of physical
wire-pair masks, including the empty-mask and zero-auxiliary cases. -/
theorem auxiliaryFreeMasks_eq_physicalMaskImage
    (physicalPairs auxiliaryPairs : ℕ) :
    (Finset.univ.filter
      (fun mask : Finset (Fin
        (physicalPairs + auxiliaryPairs)) =>
        ∀ aux : Fin auxiliaryPairs,
          Fin.natAdd physicalPairs aux ∉ mask)) =
      Finset.univ.image (physicalMaskEmbedding
        (physicalPairs := physicalPairs)
        (auxiliaryPairs := auxiliaryPairs)) := by
  ext mask
  constructor
  · intro hmem
    have haux := (Finset.mem_filter.mp hmem).2
    let physical : Finset (Fin physicalPairs) :=
      Finset.univ.filter fun pair =>
        Fin.castAdd auxiliaryPairs pair ∈ mask
    apply Finset.mem_image.mpr
    refine ⟨physical, Finset.mem_univ _, ?_⟩
    ext pair
    cases pair using Fin.addCases with
    | left pair =>
        simp [physical, physicalMaskEmbedding]
    | right aux =>
        simp [haux aux]
  · intro hmem
    obtain ⟨physical, _, rfl⟩ :=
      Finset.mem_image.mp hmem
    simp

/-- The surviving mask monomial is exactly the product of the
physical cup weights, with no extra factor from auxiliary modes. -/
theorem partialCanonicalWireWeight_prod_physicalMaskEmbedding
    {K : Type} [CommMonoidWithZero K]
    {physicalPairs auxiliaryPairs : ℕ}
    (weight : Fin physicalPairs → K)
    (mask : Finset (Fin physicalPairs)) :
    (∏ pair ∈ physicalMaskEmbedding
      (auxiliaryPairs := auxiliaryPairs) mask,
      partialCanonicalWireWeight weight pair) =
        ∏ pair ∈ mask, weight pair := by
  simp [physicalMaskEmbedding]

/-- The augmented Pfaffian contraction sum can be indexed by
physical cup masks only. The local principal matrix retains every
auxiliary mode and can therefore represent a singular bordered
chart without an inverse quadratic form. -/
theorem pfaffian_add_partialCanonicalWire_eq_physicalMaskSum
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
      ∑ mask : Finset (Fin physicalPairs),
        (∏ pair ∈ mask, weight pair) *
          pfaffian (SymPlGH.Core.Gaussian.occupiedQuadratic
            matrix (canonicalFockModesOutsideMask
              (physicalMaskEmbedding
                (auxiliaryPairs := auxiliaryPairs) mask))) := by
  rw [pfaffian_add_partialCanonicalWire_eq_forcedAuxSum
    matrix hskew weight]
  rw [auxiliaryFreeMasks_eq_physicalMaskImage]
  rw [Finset.sum_image (by
    intro x _ y _ hxy
    exact Finset.map_injective
      ⟨Fin.castAdd auxiliaryPairs,
        Fin.castAdd_injective physicalPairs auxiliaryPairs⟩ hxy)]
  apply Finset.sum_congr rfl
  intro mask _
  rw [partialCanonicalWireWeight_prod_physicalMaskEmbedding]

end SymPlGH.Algorithm.Pfaffian.Gaussian
