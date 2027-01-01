module

public import SymPlGH.Source.Map.MapFaceDualConnectivity

/-!
# Executable bounded closure of face-and-edge moves

Replacing the primal rotation table by the computable face successor
turns the `MapCode.reachableFrom` procedure into a bounded
dual routing search. This is a source-data construction; the map need
not itself be planar, and it carries no physical colour gadget.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- The finite map table whose rotation is the old face successor. -/
def faceDualCode (code : MapCode) : MapCode where
  dartCount := code.dartCount
  rotation := code.faceRotation
  pairing := code.pairing

/-- The face dual of a well-formed map is well formed. -/
theorem faceDualCode_wellFormed (code : MapCode)
    (hwell : code.WellFormed) :
    code.faceDualCode.WellFormed := by
  refine ⟨?_, hwell.2.1, hwell.2.2⟩
  exact (code.facePermutation hwell).bijective

/-- Every dual routing query is answered by exactly `dartCount`
rounds of the executable finite closure. -/
theorem faceDualCode_reachableFrom_iff
    (code : MapCode) (hwell : code.WellFormed)
    (source target : Fin code.dartCount) :
    target ∈ code.faceDualCode.reachableFrom source ↔
      Relation.EqvGen code.FaceDualStep source target := by
  exact (code.faceDualCode.mem_reachableFrom_iff_eqvGen
    (code.faceDualCode_wellFormed hwell) source target)

/-- The face dual of a well-formed map is connected exactly when the map is. -/
theorem faceDualCode_connected_iff
    (code : MapCode) (hwell : code.WellFormed) :
    code.faceDualCode.Connected ↔ code.Connected := by
  rw [code.connected_iff_faceDual_connected hwell]
  constructor
  · intro hconnected source target
    exact (code.faceDualCode_reachableFrom_iff hwell source target).mp
      (hconnected source target)
  · intro hconnected source target
    exact (code.faceDualCode_reachableFrom_iff hwell source target).mpr
      (hconnected source target)

end SymPlGH.Source.MapCode
