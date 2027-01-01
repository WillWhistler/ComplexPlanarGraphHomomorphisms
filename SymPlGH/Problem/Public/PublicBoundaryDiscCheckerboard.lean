module

public import SymPlGH.Problem.Public.PublicBoundaryDiscHosts
public import SymPlGH.Problem.Public.PublicComputedCheckerboard
public import SymPlGH.Core.Finite.FiniteBooleanFourthDifferenceDotSign

/-!
# One shore of the face checkerboard

In a closed map with a face checkerboard, exactly one dart of
each physical edge has the chosen face colour. If that colour
has one face, its ordered tour traverses each input occurrence
once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation PlanarCounting.Statement SymPlGH.Medial
open PlanarHom.RadialPotts.Assembly

variable (input : PlaneGraphInput)

private abbrev publicBoundaryEdgeClass (dart : Fin (publicBoundaryDiscMap input).dartCount) :
    SourceEdge (publicBoundaryDiscMap input)
      (computedRotationMap_wellFormed input.val.toPlanarHomMixedCode
        (input.val.toPlanarHomMixedCode_valid (Classical.choose input.property))) :=
  ⟦dart⟧

private theorem publicBoundaryEdgeEquiv_apply (dart : Fin (publicBoundaryDiscMap input).dartCount) :
    input.val.computedMapEdgeEquiv (Classical.choose input.property) (publicBoundaryEdgeClass input dart) =
      publicDiscDartEdge input dart := by
  let g := input.val.toPlanarHomMixedCode
  obtain ⟨typed, rfl⟩ := (dartIndexEquiv g.edges.length).surjective dart
  apply Fin.ext
  change ((dartIndexEquiv g.edges.length).symm (dartIndexEquiv g.edges.length typed)).1.val = _
  rw [Equiv.symm_apply_apply]
  exact (congrArg Prod.fst (arithmeticDart_dartIndexEquiv typed)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The writer's edge address is exactly the original occurrence,
with the two darts identified by the physical pairing. -/
theorem publicDiscDartEdge_eq_iff (d e : Fin (publicBoundaryDiscMap input).dartCount) :
    publicDiscDartEdge input d = publicDiscDartEdge input e ↔
      (publicBoundaryDiscMap input).SamePhysicalEdge d e := by
  let good := computedRotationMap_wellFormed input.val.toPlanarHomMixedCode
    (input.val.toPlanarHomMixedCode_valid (Classical.choose input.property))
  rw [← publicBoundaryEdgeEquiv_apply input d, ← publicBoundaryEdgeEquiv_apply input e,
    Equiv.apply_eq_iff_eq, Quotient.eq]
  exact ((publicBoundaryDiscMap input).samePhysicalEdge_iff_pairingSameCycle good d e).symm

/-- Every edge of the public disc input carries a dart. -/
theorem publicDiscDartEdge_surjective :
    Function.Surjective (publicDiscDartEdge input) := by
  intro edge
  obtain ⟨orbit, eq⟩ := (input.val.computedMapEdgeEquiv (Classical.choose input.property)).surjective edge
  obtain ⟨dart, rfl⟩ := Quotient.exists_rep orbit
  exact ⟨dart, (publicBoundaryEdgeEquiv_apply input dart).symm.trans eq⟩

variable (plane : (publicBoundaryDiscMap input).IsPlane)
variable (start : Fin (publicBoundaryDiscMap input).dartCount)
local notation "Map" => publicBoundaryDiscMap input
local notation "Face" => MapCode.facePermutation (publicBoundaryDiscMap input) (And.left plane)
local notation "Tour" => MapCode.orbitPortList Face start

end SymPlGH.Record
