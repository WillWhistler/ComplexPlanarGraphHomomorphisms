module

public import SymPlGH.Algorithm.Pfaffian.FaceCutRegion
public import SymPlGH.Algorithm.Pfaffian.RowPlanarComponentCycleCutDuality

/-!
# Face regions in componentwise planar row/flag maps

The componentwise cycle-cut theorem gives a face marking without
choosing a root row. Its bit-one faces form a region with exactly the
requested labelled boundary rows. This works for disconnected maps.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Source
open SymPlGH.Source.Permutation
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]
variable (system : PermutationSystem (E × Fin 2))

/-- Any even-incidence row set of a componentwise planar map is the
boundary of a face region, including when the row type is empty. -/
theorem exists_faceRegion_with_boundaryRows_of_componentEuler
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (hEuler : Fintype.card (OrbitQuotient system.left) +
      Fintype.card (FaceOrbit system) =
        Fintype.card E +
          2 * Fintype.card system.ComponentQuotient)
    (cycleRows : Finset E)
    (hcycle : edgeParityMap (rowVertexSource system)
      (rowVertexTarget system)
        (rowSetBits cycleRows) = 0) :
    ∃ region : Finset (FaceOrbit system),
      faceRegionBoundaryRows system region = cycleRows := by
  obtain ⟨faceBit, hfaceBit⟩ :=
    row_exists_faceBits_for_vertexCycle_of_componentEuler
      system hflag hEuler (rowSetBits cycleRows) hcycle
  refine ⟨faceBitRegion system faceBit, ?_⟩
  ext row
  rw [mem_faceRegionBoundaryRows_iff_cutBit_one system faceBit row]
  rw [congrFun hfaceBit row]
  by_cases hrow : row ∈ cycleRows <;> simp [rowSetBits, hrow]

end
end SymPlGH.Algorithm.Pfaffian
