module

public import SymPlGH.Bridge.Numeric.NumericMapFaceCrossingReachability
public import SymPlGH.Bridge.Numeric.NumericDirectedReachFoldProgram
public import SymPlGH.Bridge.Numeric.NumericMapReachabilityProgram

/-!
# Source-paid closure on the original dual face graph

The input map tables print their oriented face-crossing edges. One unit
marker per original dart then pays for a complete directed-closure
round on that edge row. The output is the reached list after exactly
the original dart count's worth of rounds.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Source

abbrev N_numericMapFaceReachabilityProgram := natBitEncoding
abbrev NumericMapFaceReachabilityProgram.Row := listBitEncoding N_numericMapFaceReachabilityProgram
open NumericMapFaceReachabilityProgram
abbrev NumericMapFaceReachabilityProgram.Tables := prodBitEncoding Row Row
abbrev NumericMapFaceReachabilityProgram.Edge := prodBitEncoding N_numericMapFaceReachabilityProgram N_numericMapFaceReachabilityProgram
abbrev NumericMapFaceReachabilityProgram.Edges := listBitEncoding Edge
abbrev NumericMapFaceReachabilityProgram.State := prodBitEncoding Edges Row
abbrev NumericMapFaceReachabilityProgram.Input := prodBitEncoding Tables N_numericMapFaceReachabilityProgram

/-- The source-table length controls the number of standard-TM2 dual
reachability rounds. The machine is total on malformed table words. -/
noncomputable def numericMapFaceReachabilityProgram :
    Program ((List ℕ × List ℕ) × ℕ) (List ℕ) Input Row := by
  let tables : Program _ _ Input Tables := projectFirst Tables N_numericMapFaceReachabilityProgram
  let start : Program _ _ Input N_numericMapFaceReachabilityProgram := projectSecond Tables N_numericMapFaceReachabilityProgram
  let edges : Program _ _ Input Edges :=
    numericMapFaceCrossingRowsProgram.comp tables
  let initial : Program _ _ Input State :=
    edges.fanout ((singletonFramedList N_numericMapFaceReachabilityProgram).comp start)
  let rotation : Program _ _ Input Row :=
    (projectFirst Row Row).comp tables
  let markers : Program _ _ Input (listBitEncoding unitBitEncoding) :=
    numericMapReachMarkersProgram.comp rotation
  let folded : Program _ _ Input State :=
    numericDirectedReachFoldProgram.comp (initial.fanout markers)
  exact (projectSecond Edges Row).comp folded

@[simp] theorem numericMapFaceReachabilityProgram_run
    (rotation pairing : List ℕ) (start : ℕ) :
    numericMapFaceReachabilityProgram.run
        ((rotation, pairing), start) =
      (stateAfter numericDirectedReachMarkerStep
        (numericMapFaceCrossingRowsProgram.run
          (rotation, pairing), [start])
        (List.replicate rotation.length ())).2 := by
  simp [numericMapFaceReachabilityProgram]

/-- On a valid source, the printed edge relation is exactly the
original numeric face-crossing relation. -/
theorem numericMapFaceReachabilityProgram_mapCode_run
    (code : MapCode) (start : NumericFace code) :
    numericMapFaceReachabilityProgram.run
      ((numericSuccessorTable code.rotation,
        numericSuccessorTable code.pairing), start.val.val) =
      numericDirectedReachedAt
        (numericMapFaceCrossingRowsProgram.run
          (numericSuccessorTable code.rotation,
            numericSuccessorTable code.pairing))
        start.val.val code.dartCount := by
  rw [numericMapFaceReachabilityProgram_run,
    numericSuccessorTable_length]
  rfl

end SymPlGH.Bridge
