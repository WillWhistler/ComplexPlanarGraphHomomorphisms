module

public import SymPlGH.Source.Map.MapComponentReachability

/-!
# Connectivity of the face-and-edge dual walk

The face successor is `rotation ∘ pairing`. Consequently, a walk
allowed to move along a face or across an edge has exactly the same
generated dart components as the primal rotation-and-pairing walk.
This holds for every well-formed finite map, without planarity. A
physical pair-transfer gadget across an edge would be an additional
resource; the theorem here is only the finite routing skeleton.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- One dual routing move follows a face or crosses one paired edge. -/
def FaceDualStep (code : MapCode)
    (source target : Fin code.dartCount) : Prop :=
  code.faceRotation source = target ∨
    code.pairing source = target

/-- Face-dual connectivity is ordinary component connectivity. -/
theorem faceDual_eqvGen_iff_component_eqvGen
    (code : MapCode) (hwell : code.WellFormed)
    (source target : Fin code.dartCount) :
    Relation.EqvGen code.FaceDualStep source target ↔
      Relation.EqvGen code.ComponentStep source target := by
  constructor
  · intro hwalk
    induction hwalk with
    | rel first second hstep =>
        rcases hstep with hface | hpair
        · exact Relation.EqvGen.trans first (code.pairing first) second
            (Relation.EqvGen.rel first (code.pairing first)
              (Or.inr rfl))
            (Relation.EqvGen.rel (code.pairing first) second
              (Or.inl hface))
        · exact Relation.EqvGen.rel first second (Or.inr hpair)
    | refl point => exact Relation.EqvGen.refl _
    | symm first second _ ih => exact ih.symm
    | trans first middle last _ _ ihFirst ihSecond =>
        exact Relation.EqvGen.trans first middle last ihFirst ihSecond
  · intro hwalk
    induction hwalk with
    | rel first second hstep =>
        rcases hstep with hrotation | hpair
        · have hface : code.faceRotation (code.pairing first) = second := by
            change code.rotation (code.pairing (code.pairing first)) = second
            rw [hwell.2.1 first]
            exact hrotation
          exact Relation.EqvGen.trans first (code.pairing first) second
            (Relation.EqvGen.rel first (code.pairing first)
              (Or.inr rfl))
            (Relation.EqvGen.rel (code.pairing first) second
              (Or.inl hface))
        · exact Relation.EqvGen.rel first second (Or.inr hpair)
    | refl point => exact Relation.EqvGen.refl _
    | symm first second _ ih => exact ih.symm
    | trans first middle last _ _ ihFirst ihSecond =>
        exact Relation.EqvGen.trans first middle last ihFirst ihSecond

/-- Connectedness of a well-formed source is exactly connectivity of
its finite face-and-edge routing skeleton. -/
theorem connected_iff_faceDual_connected
    (code : MapCode) (hwell : code.WellFormed) :
    code.Connected ↔
      ∀ source target : Fin code.dartCount,
        Relation.EqvGen code.FaceDualStep source target := by
  constructor
  · intro hconnected source target
    exact (code.faceDual_eqvGen_iff_component_eqvGen hwell
      source target).mpr
        ((code.mem_reachableFrom_iff_eqvGen hwell source target).mp
          (hconnected source target))
  · intro hdual source target
    exact (code.mem_reachableFrom_iff_eqvGen hwell source target).mpr
      ((code.faceDual_eqvGen_iff_component_eqvGen hwell
        source target).mp (hdual source target))

end SymPlGH.Source.MapCode
