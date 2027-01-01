module

public import SymPlGH.Problem.ComplementaryFaceInversion
public import SymPlGH.Problem.PuncturedPlaneRegion

/-!
# Make a designated actual complementary face unbounded

Pick one point in the face. Inversion transports the whole punctured
face to the unbounded region of the same edge drawing, with the pole
excluded on both sides.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set

variable {V E : Type} [Finite V] [Finite E] {G : MultiGraph V E}
  (D : PlaneDrawing G) (centre : Plane) (outside : centre ∉ D.support)

private theorem inversion_ne_centre {p : Plane} (away : p ≠ centre) : radialInversion centre p ≠ centre := by
  intro hit
  exact away ((radialInversion_involutive centre).injective (hit.trans (radialInversion_self centre).symm))

/-- An actual named complementary region becomes the unbounded
face, with exact correspondence of all its points away from the pole. -/
theorem invertAbout_unboundedFace :
    let fresh := D.invertAbout centre outside
    ∃ seed ∈ fresh.supportᶜ,
      ¬ Bornology.IsBounded (connectedComponentIn fresh.supportᶜ seed) ∧
      radialInversion centre '' (connectedComponentIn D.supportᶜ centre \ {centre}) =
        connectedComponentIn fresh.supportᶜ seed \ {centre} := by
  let fresh := D.invertAbout centre outside
  let originalFace := connectedComponentIn D.supportᶜ centre
  obtain ⟨R,positive,seed,outsideNew,unbounded,far⟩ := D.invertAbout_unboundedRay centre outside
  let exteriorFace := connectedComponentIn fresh.supportᶜ seed
  let q : Plane := (centre.1+(R+1),centre.2)
  have qAway : q ≠ centre := by
    intro hit
    have first : centre.1+(R+1) = centre.1 := congrArg Prod.fst hit
    linarith
  have originalQ : radialInversion centre q ∈ originalFace := (far (R+1) (by simp)).2
  have exteriorQ : q ∈ exteriorFace := (far (R+1) (by simp)).1
  have originalConnected : IsPreconnected (originalFace \ {centre}) :=
    IsPreconnected.diff_planePoint isPreconnected_connectedComponentIn
      (isOpen_planeComponentIn D.isCompact_support.isClosed.isOpen_compl centre) (mem_connectedComponentIn outside)
  have exteriorConnected : IsPreconnected (exteriorFace \ {centre}) := by
    by_cases hole : centre ∈ exteriorFace
    · exact IsPreconnected.diff_planePoint isPreconnected_connectedComponentIn
        (isOpen_planeComponentIn fresh.isCompact_support.isClosed.isOpen_compl seed) hole
    · have remove : exteriorFace \ {centre} = exteriorFace := by
        apply Set.Subset.antisymm Set.sdiff_subset
        exact fun p h => ⟨h,fun eq => hole (eq ▸ h)⟩
      rw [remove]
      exact isPreconnected_connectedComponentIn
  have originalImage : IsPreconnected (radialInversion centre '' (originalFace \ {centre})) :=
    originalConnected.image _ ((radialInversion_continuousOff centre).mono (fun _ hp => by exact hp.2))
  have exteriorImage : IsPreconnected (radialInversion centre '' (exteriorFace \ {centre})) :=
    exteriorConnected.image _ ((radialInversion_continuousOff centre).mono (fun _ hp => by exact hp.2))
  have toExterior : radialInversion centre '' (originalFace \ {centre}) ⊆ exteriorFace := by
    have imageOfQ : q ∈ radialInversion centre '' (originalFace \ {centre}) :=
      ⟨radialInversion centre q,⟨originalQ,inversion_ne_centre centre qAway⟩,radialInversion_involutive centre q⟩
    have included : radialInversion centre '' (originalFace \ {centre}) ⊆ fresh.supportᶜ := by
      rintro _ ⟨p,hp,rfl⟩
      exact (D.invertAbout_not_mem_iff centre outside p).mpr (connectedComponentIn_subset _ _ hp.1)
    have read := originalImage.subset_connectedComponentIn imageOfQ included
    change _ ⊆ connectedComponentIn fresh.supportᶜ seed
    rw [connectedComponentIn_eq exteriorQ]
    exact read
  have toOriginal : radialInversion centre '' (exteriorFace \ {centre}) ⊆ originalFace := by
    have imageOfQ : radialInversion centre q ∈ radialInversion centre '' (exteriorFace \ {centre}) :=
      ⟨q,⟨exteriorQ,qAway⟩,rfl⟩
    have included : radialInversion centre '' (exteriorFace \ {centre}) ⊆ D.supportᶜ := by
      rintro _ ⟨p,hp,rfl⟩
      apply (D.invertAbout_not_mem_iff centre outside (radialInversion centre p)).mp
      rw [radialInversion_involutive]
      exact connectedComponentIn_subset _ _ hp.1
    have read := exteriorImage.subset_connectedComponentIn imageOfQ included
    change _ ⊆ connectedComponentIn D.supportᶜ centre
    rw [connectedComponentIn_eq originalQ]
    exact read
  refine ⟨seed,outsideNew,unbounded,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨toExterior ⟨p,hp,rfl⟩,inversion_ne_centre centre hp.2⟩
  · intro p hp
    exact ⟨radialInversion centre p,⟨toOriginal ⟨p,hp,rfl⟩,inversion_ne_centre centre hp.2⟩,
      radialInversion_involutive centre p⟩

end PlanarHom.MultiGraph.PlaneDrawing
