module

public import SymPlGH.Algorithm.Pfaffian.RowFaceCutCycle
public import SymPlGH.Algorithm.Pfaffian.FiniteGraphCutRank
public import SymPlGH.Algorithm.Pfaffian.FaceRegionParity
public import SymPlGH.Algorithm.Pfaffian.PerfectSelectionCycleParity

/-!
# From face bits to a face region

A mod-two marking of the face orbits is the indicator of an actual
finite set of faces. Its cut vector has value one exactly on the
labelled rows crossing that set's boundary. Combined with planar
cycle-cut duality, this constructs a face region with a prescribed
even-incidence boundary row set.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Source
open SymPlGH.Source.Permutation
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]
variable (system : PermutationSystem (E × Fin 2))

/-- The set of face orbits marked with bit one. -/
def faceBitRegion (faceBit : FaceOrbit system → ZMod 2) :
    Finset (FaceOrbit system) :=
  Finset.univ.filter fun face => zmod2FlipBool (faceBit face) = true

/-- Every mod-two face bit is the membership indicator of its marked
region. -/
theorem faceBit_eq_regionIndicator
    (faceBit : FaceOrbit system → ZMod 2)
    (face : FaceOrbit system) :
    faceBit face =
      if face ∈ faceBitRegion system faceBit then 1 else 0 := by
  have hbit := (boolFlipBit_zmod2FlipBool (faceBit face)).symm
  cases hbool : zmod2FlipBool (faceBit face) with
  | false => simpa [faceBitRegion, boolFlipBit, hbool] using hbit
  | true => simpa [faceBitRegion, boolFlipBit, hbool] using hbit

/-- A row has cut value one exactly when its adjacent faces lie on
opposite sides of the marked region. -/
theorem mem_faceRegionBoundaryRows_iff_cutBit_one
    (faceBit : FaceOrbit system → ZMod 2) (row : E) :
    row ∈ faceRegionBoundaryRows system (faceBitRegion system faceBit) ↔
      endpointCutMap (rowFaceSource system) (rowFaceTarget system)
        faceBit row = 1 := by
  rw [endpointCutMap_apply]
  rw [faceBit_eq_regionIndicator system faceBit (rowFaceSource system row),
    faceBit_eq_regionIndicator system faceBit (rowFaceTarget system row)]
  by_cases hsource : rowFaceSource system row ∈ faceBitRegion system faceBit <;>
    by_cases htarget : rowFaceTarget system row ∈ faceBitRegion system faceBit <;>
      simp [faceRegionBoundaryRows, hsource, htarget]

end
end SymPlGH.Algorithm.Pfaffian
