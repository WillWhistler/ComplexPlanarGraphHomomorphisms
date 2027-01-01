module

public import SymPlGH.Source.Checkerboard.CheckerboardLiveVertexContourRoute

/-!
# The exact ordered route between consecutive live host spokes

Black host rows follow the inverse face rotation. Reversing
those rows keeps the original face classes and the same named
Steiner edges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation

variable {source : MapCode}

/-- An orbit of a forward row is the same original face in the
reversed row, at exactly the same original flag. -/
def checkerboardReverseOrbit {A : Type*} (p : Perm A) : OrbitQuotient p ≃ OrbitQuotient p.symm :=
  Quotient.congrRight (fun _ _ => sameCycle_inv.symm)

/-- Reversing the face rotation keeps the named forest connections. -/
theorem checkerboardNamedEdgeConnected_reverse (p : Perm (Fin source.dartCount)) (edges : Set source.CanonicalEdgeDart)
    (x y : OrbitQuotient p) :
    NamedEdgeConnected (source.checkerboardEdgeSource p.symm) (source.checkerboardEdgeTarget p.symm)
      edges (checkerboardReverseOrbit p x) (checkerboardReverseOrbit p y) ↔
    NamedEdgeConnected (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p) edges x y := by
  let flip := checkerboardReverseOrbit p
  constructor
  · intro route
    have read := eqvGen_map_of_rel flip.symm
      (sourceRelation := NamedEdgeStep (source.checkerboardEdgeSource p.symm) (source.checkerboardEdgeTarget p.symm) edges)
      (targetRelation := NamedEdgeStep (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p) edges)
      (by
        rintro _ _ ⟨edge,chosen,rfl,rfl⟩
        exact EqvGen.rel _ _ ⟨edge,chosen,(flip.symm_apply_apply (source.checkerboardEdgeSource p edge)).symm,
          (flip.symm_apply_apply (source.checkerboardEdgeTarget p edge)).symm⟩) route
    simpa only [flip,Equiv.symm_apply_apply] using read
  · apply eqvGen_map_of_rel flip
    rintro _ _ ⟨edge,chosen,rfl,rfl⟩
    exact EqvGen.rel _ _ ⟨edge,chosen,rfl,rfl⟩

/-- Orbit reversal retains the same original forest, including all
unmarked components. -/
theorem checkerboardNamedEdgeForest_reverse (p : Perm (Fin source.dartCount)) (edges : Set source.CanonicalEdgeDart)
    (forest : NamedEdgeForest (source.checkerboardEdgeSource p) (source.checkerboardEdgeTarget p) edges) :
    NamedEdgeForest (source.checkerboardEdgeSource p.symm) (source.checkerboardEdgeTarget p.symm) edges := by
  intro edge chosen route
  exact forest edge chosen ((checkerboardNamedEdgeConnected_reverse p _ _ _).mp route)

variable {current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)

private abbrev oldFace := source.rotationPermutation well * source.pairingPermutation well
private abbrev newFace := current.rotationPermutation valid * current.pairingPermutation valid

end SymPlGH.Source.MapCode
