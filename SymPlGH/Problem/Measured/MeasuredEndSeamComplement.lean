module

public import SymPlGH.Problem.Selected.SelectedRedexNeighbourhood
public import SymPlGH.Problem.RedexDiskSeamArc
public import SymPlGH.Problem.Measured.MeasuredRedexPorts
public import SymPlGH.Problem.RadialSectors
public import SymPlGH.Source.CircleOrderedReturnRails
/-!
# The exposed circle arc opposite a single sewn cap

The two ends are the original band's two side contacts.
The complementary arc retains the other named directions
on the same measured vertex circle.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- The complementary arc of a literal segment on a disk frontier
has the same named endpoints and is placed on the same frontier. -/
theorem exists_diskFrontierComplementPath (H : Plane ≃ₜ Plane) {seam : Set Plane} {p q : Plane}
    (cap : Schoenflies.IsArcBetween (euclideanCoordinates '' seam) (euclideanCoordinates p) (euclideanCoordinates q))
    (within : seam ⊆ frontier (homeomorphicClosedDisk H)) :
    ∃ arc : Path p q, Function.Injective arc ∧
      range arc ∪ seam = frontier (homeomorphicClosedDisk H) ∧
      range arc ∩ seam = {p,q} := by
  obtain ⟨other,⟨f,continuous,simple,image,first,last⟩,cover,meet⟩ :=
    (homeomorphicClosedDisk_frontier_isJordan H).exists_arcComplement_of_arc cap (image_mono within) cap.ne
  let arc : Path p q :=
    { toContinuousMap := ⟨fun t => euclideanCoordinates.symm (f t),
        euclideanCoordinates.symm.continuous.comp (continuous.domRestrict)⟩
      source' := by change euclideanCoordinates.symm (f 0) = p; rw [first,euclideanCoordinates.symm_apply_apply]
      target' := by change euclideanCoordinates.symm (f 1) = q; rw [last,euclideanCoordinates.symm_apply_apply] }
  have exactOther : euclideanCoordinates '' range arc = other := by
    rw [← image]
    apply Set.Subset.antisymm
    · rintro x ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨t,t.property,euclideanCoordinates.apply_symm_apply _ |>.symm⟩
    · rintro x ⟨t,within,rfl⟩
      exact ⟨arc ⟨t,within⟩,⟨⟨t,within⟩,rfl⟩,euclideanCoordinates.apply_symm_apply _⟩

  refine ⟨arc,fun x y equal => Subtype.ext (simple x.property y.property (euclideanCoordinates.symm.injective equal)),?_,?_⟩
  · apply Set.image_injective.mpr euclideanCoordinates.injective
    rw [image_union,exactOther,cover]
  · apply Set.image_injective.mpr euclideanCoordinates.injective
    rw [image_inter euclideanCoordinates.injective,exactOther,meet,image_pair]

end PlanarHom.MultiGraph

namespace PlanarHom.MultiGraph.PlaneDrawing.MeasuredRedexBandFamily

open Set unitInterval Kasteleyn PlanarityLRRealization RadialPottsAssemblyGeometry CirclePoleChart
open SymPlGH.Bridge.RotationWheel

variable {V E : Type} {G : MultiGraph V E} [DecidableEq (Dart E)]
variable {rows : RotationRows G} {D : MeasuredPlaneDrawing rows} {ρ : ℝ} {obstacle : Set Plane}
variable (F : MeasuredRedexBandFamily D ρ obstacle)

end PlanarHom.MultiGraph.PlaneDrawing.MeasuredRedexBandFamily
