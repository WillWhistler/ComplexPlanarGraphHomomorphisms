module

public import SymPlGH.Source.Numeric.NumericMapVertexRepresentativesProgram
public import SymPlGH.Source.OrbitCountBridge
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Source-paid count of finite permutation orbits

The standard TM2 `numericVertexRepresentatives` prints one least dart per rotation orbit.
Taking the framed length gives a source-paid orbit count for any finite
permutation table. This applies to both vertex and face rotations of a
numbered combinatorial map.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

abbrev N_numericPermutationOrbitCountProgram := natBitEncoding
abbrev NumericPermutationOrbitCountProgram.NL := listBitEncoding N_numericPermutationOrbitCountProgram
open NumericPermutationOrbitCountProgram

/-- Standard TM2 counting the least representatives printed from the
physical finite successor table. -/
noncomputable def numericPermutationOrbitCountProgram :
    Program (List ℕ) ℕ NL N_numericPermutationOrbitCountProgram :=
  (lengthFramedList N_numericPermutationOrbitCountProgram).comp numericVertexRepresentatives

/-- The orbit count program counts the orbit representatives. -/
@[simp] theorem numericPermutationOrbitCountProgram_run
    (table : List ℕ) :
    numericPermutationOrbitCountProgram.run table =
      (numericVertexRepresentatives.run table).length := by
  simp [numericPermutationOrbitCountProgram, lengthFramedList_run]

private theorem isOrbitMin_iff_orbitId_fixed
    {count : ℕ} (permutation : Equiv.Perm (Fin count))
    (dart : Fin count) :
    MapCode.isOrbitMin (permutation : Fin count → Fin count) dart = true ↔
      dart = permutationOrbitId permutation dart := by
  rw [Permutation.isOrbitMin_iff_sameCycle_min
    permutation permutation (by intro _; rfl) dart]
  constructor
  · intro hminimal
    exact le_antisymm
      (hminimal _ (permutationOrbitId_sameCycle permutation dart))
      (permutationOrbitId_le permutation dart)
  · intro hfixed target hsame
    rw [hfixed]
    exact permutationOrbitId_le_of_sameCycle
      permutation dart target hsame

/-- On a finite permutation, the source-paid numeric program computes
exactly the proof-side `MapCode.countOrbits`. -/
theorem numericPermutationOrbitCountProgram_permutation
    {count : ℕ} (permutation : Equiv.Perm (Fin count)) :
    numericPermutationOrbitCountProgram.run
        (numericSuccessorTable permutation) =
      MapCode.countOrbits permutation := by
  let code : MapCode :=
    ⟨count, permutation, id⟩
  rw [numericPermutationOrbitCountProgram_run]
  have hprinted := numericVertexRepresentatives_mapCode code
  change numericVertexRepresentatives.run
      (numericSuccessorTable permutation) = _ at hprinted
  rw [hprinted, List.length_map]
  let selected :=
    (List.finRange count).filter
      (fun dart => decide
        (dart.val = (permutationOrbitId permutation dart).val))
  have hnodup : selected.Nodup :=
    (List.nodup_finRange count).filter _
  have hcard : selected.length =
      (Finset.univ.filter fun dart : Fin count =>
        dart = permutationOrbitId permutation dart).card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    simp [selected, List.toFinset_filter]
    congr 1
  rw [hcard]
  unfold MapCode.countOrbits
  congr 1
  ext dart
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (isOrbitMin_iff_orbitId_fixed permutation dart).symm

/-- The generic costed orbit counter is the vertex count of a
well-formed finite map. -/
theorem numericPermutationOrbitCountProgram_vertexCount
    (code : MapCode) (hwell : code.WellFormed) :
    numericPermutationOrbitCountProgram.run
        (numericSuccessorTable code.rotation) =
      code.vertexCount := by
  have hrotation : code.rotation =
      (code.rotationPermutation hwell : Fin code.dartCount → Fin code.dartCount) :=
    funext (code.rotationPermutation_apply hwell)
  rw [hrotation]
  exact numericPermutationOrbitCountProgram_permutation
    (code.rotationPermutation hwell)

/-- Applied to the face successor table, the same standard TM2 gives
the exact number of face orbits. -/
theorem numericPermutationOrbitCountProgram_faceCount
    (code : MapCode) (hwell : code.WellFormed) :
    numericPermutationOrbitCountProgram.run
        (numericSuccessorTable code.faceRotation) =
      code.faceCount := by
  have hface : code.faceRotation =
      (code.facePermutation hwell : Fin code.dartCount → Fin code.dartCount) :=
    funext (code.facePermutation_apply hwell)
  rw [hface]
  exact numericPermutationOrbitCountProgram_permutation
    (code.facePermutation hwell)

end SymPlGH.Source
