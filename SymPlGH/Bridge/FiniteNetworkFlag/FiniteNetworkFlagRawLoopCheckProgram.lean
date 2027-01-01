module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawBaseCheckProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawEndpointProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawEndpointFinite
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTupleDecode
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTriangleFilterProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagDenseTriangle
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Source-paid literal self-loop agreement

For each physical wire and tuple row, compare the two endpoint
vertices. When they agree and the tuple belongs to that vertex, the
two actual row entries must agree. The padded candidate enumeration
already pays for every wire/tuple pair; its extra side bits repeat the
same check.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFlagRawLoopCheckProgram := natBitEncoding
abbrev B_finiteNetworkFlagRawLoopCheckProgram := boolBitEncoding
abbrev Raw_finiteNetworkFlagRawLoopCheckProgram := finiteNetworkFlagRawInputEncoding
abbrev FiniteNetworkFlagRawLoopCheckProgram.NB := prodBitEncoding N_finiteNetworkFlagRawLoopCheckProgram B_finiteNetworkFlagRawLoopCheckProgram
open FiniteNetworkFlagRawLoopCheckProgram
abbrev FiniteNetworkFlagRawLoopCheckProgram.NBB := prodBitEncoding NB B_finiteNetworkFlagRawLoopCheckProgram
abbrev FiniteNetworkFlagRawLoopCheckProgram.Candidate := prodBitEncoding NBB N_finiteNetworkFlagRawLoopCheckProgram
abbrev Input_finiteNetworkFlagRawLoopCheckProgram := prodBitEncoding Raw_finiteNetworkFlagRawLoopCheckProgram Candidate

/-- A padded candidate determines the same two physical wire ends,
regardless of its own end and face bits. -/
noncomputable def rawLoopEndCandidateProgram (side : Bool) :
    Program (FiniteNetworkFlagRawInput ×
      (((ℕ × Bool) × Bool) × ℕ))
      (((ℕ × Bool) × Bool) × ℕ) Input_finiteNetworkFlagRawLoopCheckProgram Candidate := by
  let candidate : Program _ _ Input_finiteNetworkFlagRawLoopCheckProgram Candidate := projectSecond Raw_finiteNetworkFlagRawLoopCheckProgram Candidate
  let wire : Program _ _ Input_finiteNetworkFlagRawLoopCheckProgram N_finiteNetworkFlagRawLoopCheckProgram :=
    (projectFirst N_finiteNetworkFlagRawLoopCheckProgram B_finiteNetworkFlagRawLoopCheckProgram).comp
      ((projectFirst NB B_finiteNetworkFlagRawLoopCheckProgram).comp
        ((projectFirst NBB N_finiteNetworkFlagRawLoopCheckProgram).comp candidate))
  let tuple : Program _ _ Input_finiteNetworkFlagRawLoopCheckProgram N_finiteNetworkFlagRawLoopCheckProgram :=
    (projectSecond NBB N_finiteNetworkFlagRawLoopCheckProgram).comp candidate
  let endSide : Program _ _ Input_finiteNetworkFlagRawLoopCheckProgram B_finiteNetworkFlagRawLoopCheckProgram := constant Input_finiteNetworkFlagRawLoopCheckProgram B_finiteNetworkFlagRawLoopCheckProgram side
  let faceSide : Program _ _ Input_finiteNetworkFlagRawLoopCheckProgram B_finiteNetworkFlagRawLoopCheckProgram := constant Input_finiteNetworkFlagRawLoopCheckProgram B_finiteNetworkFlagRawLoopCheckProgram false
  exact (((wire.fanout endSide).fanout faceSide).fanout tuple)

@[simp] theorem rawLoopEndCandidateProgram_run
    (side : Bool)
    (input : FiniteNetworkFlagRawInput)
    (candidate : (((ℕ × Bool) × Bool) × ℕ)) :
    (rawLoopEndCandidateProgram side).run (input, candidate) =
      (((candidate.1.1.1, side), false), candidate.2) := rfl

/-- The finite Boolean tested for each padded candidate. -/
noncomputable def finiteNetworkFlagRawLoopPairValid
    (input : FiniteNetworkFlagRawInput)
    (candidate : (((ℕ × Bool) × Bool) × ℕ)) : Bool :=
  let left := (((candidate.1.1.1, false), false), candidate.2)
  let right := (((candidate.1.1.1, true), false), candidate.2)
  if finiteNetworkFlagRawEndVertexProgram.run (input, left) =
      finiteNetworkFlagRawEndVertexProgram.run (input, right) &&
      finiteNetworkFlagRawTriangleAllowed input left then
    decide (finiteNetworkFlagRawEndLabelProgram.run (input, left) =
      finiteNetworkFlagRawEndLabelProgram.run (input, right))
  else true

/-- A standard-TM2 check of both end vertices, membership of the
tuple at that vertex and equality of the two located labels. -/
noncomputable def finiteNetworkFlagRawLoopPairProgram :
    Program (FiniteNetworkFlagRawInput ×
      (((ℕ × Bool) × Bool) × ℕ)) Bool Input_finiteNetworkFlagRawLoopCheckProgram B_finiteNetworkFlagRawLoopCheckProgram := by
  let source : Program _ _ Input_finiteNetworkFlagRawLoopCheckProgram Raw_finiteNetworkFlagRawLoopCheckProgram := projectFirst Raw_finiteNetworkFlagRawLoopCheckProgram Candidate
  let left : Program _ _ Input_finiteNetworkFlagRawLoopCheckProgram Candidate :=
    rawLoopEndCandidateProgram false
  let right : Program _ _ Input_finiteNetworkFlagRawLoopCheckProgram Candidate :=
    rawLoopEndCandidateProgram true
  let left_input : Program _ _ Input_finiteNetworkFlagRawLoopCheckProgram Input_finiteNetworkFlagRawLoopCheckProgram := source.fanout left
  let right_input : Program _ _ Input_finiteNetworkFlagRawLoopCheckProgram Input_finiteNetworkFlagRawLoopCheckProgram := source.fanout right
  let sameVertex : Program _ _ Input_finiteNetworkFlagRawLoopCheckProgram B_finiteNetworkFlagRawLoopCheckProgram :=
    equal.comp
      ((finiteNetworkFlagRawEndVertexProgram.comp left_input).fanout
        (finiteNetworkFlagRawEndVertexProgram.comp right_input))
  let atVertex : Program _ _ Input_finiteNetworkFlagRawLoopCheckProgram B_finiteNetworkFlagRawLoopCheckProgram :=
    finiteNetworkFlagRawTriangleAllowedProgram.comp left_input
  let sameLabel : Program _ _ Input_finiteNetworkFlagRawLoopCheckProgram B_finiteNetworkFlagRawLoopCheckProgram :=
    equal.comp
      ((finiteNetworkFlagRawEndLabelProgram.comp left_input).fanout
        (finiteNetworkFlagRawEndLabelProgram.comp right_input))
  let premise : Program _ _ Input_finiteNetworkFlagRawLoopCheckProgram B_finiteNetworkFlagRawLoopCheckProgram :=
    andBoolProgram.comp (sameVertex.fanout atVertex)
  let whenFalse : Program _ _ Input_finiteNetworkFlagRawLoopCheckProgram B_finiteNetworkFlagRawLoopCheckProgram := constant Input_finiteNetworkFlagRawLoopCheckProgram B_finiteNetworkFlagRawLoopCheckProgram true
  exact ((selectByBool B_finiteNetworkFlagRawLoopCheckProgram).comp
    (premise.fanout (sameLabel.fanout whenFalse))).transport
      (fun input => finiteNetworkFlagRawLoopPairValid input.1 input.2)
      (by
        rintro ⟨raw, candidate⟩
        simp [finiteNetworkFlagRawLoopPairValid,
          source, left, right, left_input, right_input,
          sameVertex, atVertex, sameLabel, premise, whenFalse])

/-- The loop pair program checks a candidate loop pair. -/
@[simp] theorem finiteNetworkFlagRawLoopPairProgram_run
    (input : FiniteNetworkFlagRawInput)
    (candidate : (((ℕ × Bool) × Bool) × ℕ)) :
    finiteNetworkFlagRawLoopPairProgram.run (input, candidate) =
      finiteNetworkFlagRawLoopPairValid input candidate := rfl

/-- Check every source-paid padded wire/tuple candidate. -/
noncomputable def finiteNetworkFlagRawLoopCheckProgram :
    Program FiniteNetworkFlagRawInput Bool Raw_finiteNetworkFlagRawLoopCheckProgram B_finiteNetworkFlagRawLoopCheckProgram :=
  allBoolFramedListProgram.comp
    ((retainedWordRow finiteNetworkFlagRawLoopPairProgram).comp
      ((Program.identity Raw_finiteNetworkFlagRawLoopCheckProgram).fanout
        finiteNetworkFlagRawTriangleCandidatesProgram))

/-- The loop check program checks all triangle candidates. -/
@[simp] theorem finiteNetworkFlagRawLoopCheckProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawLoopCheckProgram.run input =
      ((finiteNetworkFlagRawTriangleCandidatesProgram.run input).map
        (finiteNetworkFlagRawLoopPairValid input)).foldl
          (fun accumulated valid => accumulated && valid) true := by
  simp [finiteNetworkFlagRawLoopCheckProgram,
    allBoolFramedListProgram_run]

end SymPlGH.Bridge
