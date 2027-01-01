module

public import SymPlGH.Bridge.Numeric.NumericDirectedFirstArrival
public import SymPlGH.Bridge.Numeric.NumericMapFaceReachabilityCorrect
public import SymPlGH.Bridge.Numeric.NumericMapFaceCrossingIndexedProgram

/-!
# Rank-decreasing parent crossings from first-arrival rounds

The source-paid dual closure reaches every face of a connected map.
Its first-arrival round gives a rank, and every nonroot face has an
actual oriented crossing dart from a face of lower rank.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- Earliest finite closure round of a canonical original face. -/
noncomputable def numericMapFaceFirstArrival
    (code : MapCode) (_hwell : code.WellFormed)
    (root face : NumericFace code) : ℕ :=
  numericDirectedFirstArrival
    (numericMapFaceCrossingRowsProgram.run
      (numericSuccessorTable code.rotation,
        numericSuccessorTable code.pairing))
    root.val face.val

theorem numericMapFaceFirstArrival_root
    (code : MapCode) (hwell : code.WellFormed)
    (root : NumericFace code) :
    numericMapFaceFirstArrival code hwell root root = 0 :=
  numericDirectedFirstArrival_start _ root.val

/-- A nonroot face has an incoming original dart from a face whose
first-arrival rank is strictly smaller. -/
theorem numericMapFaceFirstArrival_parent
    (code : MapCode) (hwell : code.WellFormed)
    (hconnected : code.Connected)
    (root face : NumericFace code)
    (hne : face ≠ root) :
    ∃ (parent : NumericFace code)
      (dart : Fin code.dartCount),
      numericFaceBefore code hwell dart = parent ∧
      numericFaceAfter code hwell dart = face ∧
      numericMapFaceFirstArrival code hwell root parent <
        numericMapFaceFirstArrival code hwell root face := by
  let edges := numericMapFaceCrossingRowsProgram.run
    (numericSuccessorTable code.rotation,
      numericSuccessorTable code.pairing)
  have hvalid : ∀ edge ∈ edges,
      edge.1 < code.dartCount ∧ edge.2 < code.dartCount :=
    numericMapFaceCrossingRowsProgram_valid code hwell
  have hmachine := numericMapFaceReachabilityProgram_allFaces
    code hwell hconnected root face
  rw [numericMapFaceReachabilityProgram_mapCode_run] at hmachine
  have hreach : face.val ∈ numericDirectedFiniteReachedAt
      edges root.val code.dartCount :=
    (numericDirectedReachedAt_mem_iff_finite
      edges hvalid root.val face.val code.dartCount).mp hmachine
  have hneId : face.val ≠ root.val := by
    intro heq
    exact hne (Subtype.ext heq)
  obtain ⟨source, hedge, hrank⟩ :=
    numericDirectedFirstArrival_parent
      edges root.val face.val hreach hneId
  change (source.val, face.val.val) ∈ edges at hedge
  dsimp only [edges] at hedge
  rw [numericMapFaceCrossingRowsProgram_mapCode code hwell] at hedge
  obtain ⟨dart, hpair⟩ := List.mem_ofFn.mp hedge
  have hsource : (numericFaceBefore code hwell dart).val = source := by
    apply Fin.ext
    exact congrArg Prod.fst hpair
  have hface : numericFaceAfter code hwell dart = face := by
    apply Subtype.ext
    apply Fin.ext
    exact congrArg Prod.snd hpair
  refine ⟨numericFaceBefore code hwell dart, dart, rfl, hface, ?_⟩
  change numericDirectedFirstArrival edges root.val
      (numericFaceBefore code hwell dart).val <
    numericDirectedFirstArrival edges root.val face.val
  rw [hsource]
  exact hrank

end SymPlGH.Bridge
