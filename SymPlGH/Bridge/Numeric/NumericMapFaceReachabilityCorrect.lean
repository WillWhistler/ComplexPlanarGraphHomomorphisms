module

public import SymPlGH.Bridge.Numeric.NumericMapFaceReachabilityProgram
public import SymPlGH.Bridge.Numeric.NumericDirectedFiniteRounds

/-!
# Bounded reachability of the printed original dual graph

Every printed face-crossing edge has endpoints in the original dart
carrier. The finite closure theorem therefore bounds directed
reachability by the original dart count. On a connected map, the
source-paid machine reaches every canonical face identifier.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian

theorem numericMapFaceCrossingRowsProgram_valid
    (code : MapCode) (hwell : code.WellFormed) :
    ∀ edge ∈ numericMapFaceCrossingRowsProgram.run
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing),
      edge.1 < code.dartCount ∧ edge.2 < code.dartCount := by
  rw [numericMapFaceCrossingRowsProgram_mapCode code hwell]
  intro edge hedge
  obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hedge
  exact ⟨(numericFaceBefore code hwell dart).val.isLt,
    (numericFaceAfter code hwell dart).val.isLt⟩

/-- The source-paid standard-TM2 dual closure reaches each original
face after one round per original dart. -/
theorem numericMapFaceReachabilityProgram_allFaces
    (code : MapCode) (hwell : code.WellFormed)
    (hconnected : code.Connected)
    (start target : NumericFace code) :
    target.val.val ∈ numericMapFaceReachabilityProgram.run
      ((numericSuccessorTable code.rotation,
        numericSuccessorTable code.pairing), start.val.val) := by
  let edges := numericMapFaceCrossingRowsProgram.run
    (numericSuccessorTable code.rotation,
      numericSuccessorTable code.pairing)
  have hvalid : ∀ edge ∈ edges,
      edge.1 < code.dartCount ∧ edge.2 < code.dartCount :=
    numericMapFaceCrossingRowsProgram_valid code hwell
  have hpath : Relation.ReflTransGen
      (NumericDirectedStep edges) start.val.val target.val.val :=
    numericMapFaceCrossingRowsProgram_connected
      code hwell hconnected start target
  obtain ⟨finish, hfinish, htyped⟩ :=
    numericDirectedReflTransGen_lift edges
      (fun first second : Fin code.dartCount =>
        NumericDirectedStep edges first.val second.val)
      hvalid (fun _ _ => Iff.rfl) start.val hpath
  have htarget : finish = target.val := Fin.ext hfinish
  subst finish
  rw [numericMapFaceReachabilityProgram_mapCode_run]
  exact numericDirectedReachedAt_complete_of_finite
    edges hvalid start.val target.val htyped

end SymPlGH.Bridge
