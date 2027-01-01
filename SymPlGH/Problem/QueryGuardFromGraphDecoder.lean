module

public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Problem.ReplayGuardedTypedNextProgram
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Constructing the GH query guard from a graph-code decoder

The complete graph-code promise is already decidable at polynomial
bit cost on canonical codes. A total raw-bit decoder that recovers
every canonical graph code therefore suffices to construct the
physical query guard used by adaptive replay. Its behaviour on
noncanonical words is unrestricted.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- A total raw-bit program recovering every canonical public graph
code. No planarity or endpoint-validity promise is assumed here. -/
structure PublicGraphCodeDecoder where
  program : Program (List Bool) (Option PlanarCounting.Statement.GraphCode)
    bitstringEncoding
    (optionBitEncoding graphCodeBits.toFinEncoding)
  correct : ∀ g : PlanarCounting.Statement.GraphCode,
    program.run (graphCodeBits.encode g) = some g

/-- The plane graph represented by a code accepted by the paid
endpoint-plus-LR checker. -/
noncomputable def checkedPlaneGraph (g : PlanarCounting.Statement.GraphCode) :
    Option PlaneGraphInput :=
  if h : graphPlanePromiseDecision g = true then
    some ⟨g, (graphPlanePromiseDecision_iff g).mp h⟩
  else none

/-- The checked plane graph decoder accepts every plane input. -/
theorem checkedPlaneGraph_some_of_plane (input : PlaneGraphInput) :
    ∃ query : PlaneGraphInput,
      checkedPlaneGraph input.val = some query ∧
      query.val = input.val := by
  have h : graphPlanePromiseDecision input.val = true :=
    (graphPlanePromiseDecision_iff input.val).mpr input.property
  refine ⟨⟨input.val, (graphPlanePromiseDecision_iff input.val).mp h⟩,
    ?_, rfl⟩
  simp [checkedPlaneGraph, h]

/-- The semantic check has a standard polynomial-time program, with
the original graph code as input and a proof-carrying plane graph as
output. The proof is erased from its bit representation. -/
noncomputable def checkedPlaneGraphProgram :
    Program PlanarCounting.Statement.GraphCode (Option PlaneGraphInput)
      graphCodeBits.toFinEncoding
      (optionBitEncoding publicInputBits.toFinEncoding) := by
  let E := graphCodeBits.toFinEncoding
  let O := optionBitEncoding E
  have hdecision : PolytimeComputable E boolBitEncoding
      graphPlanePromiseDecision := by
    change FP graphCodeBits BitEncoding.bool
      graphPlanePromiseDecision
    exact graphPlanePromiseDecision_polytime
  let decision : Program PlanarCounting.Statement.GraphCode Bool E boolBitEncoding :=
    Program.ofPolytime E boolBitEncoding
      graphPlanePromiseDecision hdecision
  let present : Program PlanarCounting.Statement.GraphCode (Option PlanarCounting.Statement.GraphCode) E O :=
    (optionSome E).comp (Program.identity E)
  let absent : Program PlanarCounting.Statement.GraphCode (Option PlanarCounting.Statement.GraphCode) E O :=
    constant E O none
  let raw : Program PlanarCounting.Statement.GraphCode (Option PlanarCounting.Statement.GraphCode) E O :=
    (selectByBool O).comp
      (decision.fanout (present.fanout absent))
  let function := checkedPlaneGraph
  have houtput : ∀ g,
      O.encode (raw.run g) =
        (optionBitEncoding publicInputBits.toFinEncoding).encode
          (function g) := by
    intro g
    have hraw : raw.run g =
        if graphPlanePromiseDecision g then some g else none := by
      simp [raw, decision, present, absent]
    rw [hraw]
    by_cases h : graphPlanePromiseDecision g = true
    · simp [function, checkedPlaneGraph, h,
        O, optionBitEncoding]
      change graphCodeBits.encode g =
        publicInputBits.encode
          (⟨g, (graphPlanePromiseDecision_iff g).mp h⟩ : PlaneGraphInput)
      exact graphCodeBits_encode_plane
        ⟨g, (graphPlanePromiseDecision_iff g).mp h⟩
    · simp [function, checkedPlaneGraph, h,
        O, optionBitEncoding]
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      id function (by intro _; rfl) houtput raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      id function (by intro _; rfl) houtput raw.polytime }

/-- Running `checkedPlaneGraphProgram` on `g` returns `checkedPlaneGraph g`. -/
@[simp] theorem checkedPlaneGraphProgram_run (g : PlanarCounting.Statement.GraphCode) :
    checkedPlaneGraphProgram.run g = checkedPlaneGraph g := rfl

/-- A total canonical graph-code decoder and the checked LR decision
produce the raw-query guard required by the replay construction. -/
noncomputable def PublicGraphCodeDecoder.toQueryGuard
    {q : ℕ} (P : Presentation q)
    (decoder : PublicGraphCodeDecoder) : PublicQueryGuard P := by
  let optional := (mapOptionProgram checkedPlaneGraphProgram
    (PlanarCounting.Statement.GraphCode.mk 0 [])).comp decoder.program
  let program :=
    (optionGetD (optionBitEncoding publicInputBits.toFinEncoding) none).comp
      optional
  refine ⟨program, ?_⟩
  intro raw hvalid
  obtain ⟨input, hinput⟩ := hvalid
  have hraw : graphCodeBits.encode input.val = raw := by
    simpa only [graphCodeBits_encode_plane] using hinput
  obtain ⟨query, hchecked, hcode⟩ :=
    checkedPlaneGraph_some_of_plane input
  refine ⟨query, ?_, ?_⟩
  · simp only [program, optional, Program.comp_run,
      optionGetD_run, mapOptionProgram_run]
    rw [← hraw, decoder.correct input.val]
    simp only [Option.map_some, checkedPlaneGraphProgram_run,
      hchecked, Option.getD_some]
  · rw [← hraw, ← hcode]
    exact (graphCodeBits_encode_plane query).symm

end SymPlGH.GHStatement
