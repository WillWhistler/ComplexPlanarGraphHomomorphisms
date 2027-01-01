module

public import SymPlGH.Problem.Planar.PlanarHomInputWriter
public import SymPlGH.Problem.Graph.GraphCodeRawParserSpec
public import SymPlGH.Problem.Public.PublicBitPromise
public import PlanarHom.PlanarityLRConstraintMachines
public import PlanarHom.PlanarityLRFullGraphPlanarity
public import PlanarHom.OccurrenceKasteleynPivotMachines
public import PlanarHom.UnaryNatConversionMachine
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine

/-!
# Costed planarity decision on public graph codes

The LR decision is run on the one-label mixed code representing the public
multigraph. Its input writer reads the public graph encoding, including loops,
parallel edges and isolated vertices. The equivalence with the plane-drawing
promise requires endpoint validity, which is a separate condition on raw
graph codes.
-/

@[expose] public section

noncomputable section

namespace PlanarCounting.Statement

open PlanarHom.Complexity
open PlanarHom.PlanarityLRConstraints

/-- The public graph encoding written with fixed three-bit symbols and
decoded by the explicit total graph-code parser. -/
def graphCodeBits : BitEncoding GraphCode where
  encode graph := SymPlGH.Bridge.encodeAlphabetWord
    (encodeGraphCode graph)
  decode := decodePublicGraphCodeBits
  decode_encode := decodePublicGraphCodeBits_encodeGraphCode

/-- Run the checked LR decision on the public graph's one-label code. -/
def graphPlanarDecision (g : GraphCode) : Bool :=
  (decideAligned g.toPlanarHomMixedCode).1

/-- On endpoint-valid codes, the Boolean decision tests the actual
topological plane-drawing promise. -/
theorem graphPlanarDecision_iff_isPlane
    (g : GraphCode) (h : g.Valid) :
    graphPlanarDecision g = true ↔ (g.toGraph h).IsPlane := by
  exact (PlanarHom.PlanarityLRRealization.decideAligned_accepts_iff_planarValid
    g.toPlanarHomMixedCode (g.toPlanarHomMixedCode_valid h)).trans
    (g.toPlanarHomMixedCode_planarValid_iff h)

/-- The public input writer is polynomial-time on every encoded graph
code, including codes that violate the endpoint or planarity promise. -/
theorem graphToMixed_polytime :
    FP graphCodeBits MixedCode.encoding
      GraphCode.toPlanarHomMixedCode := by
  have hunbit : Nonempty (Turing.TM2ComputableInPolyTime
      graphCodeBits.encode encodeGraphCode
      (id : GraphCode → GraphCode)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodeGraphCode encodeGraphCode_injective⟩
  have hgraph : Nonempty (Turing.TM2ComputableInPolyTime
      encodeGraphCode MixedCode.encoding.encode
      GraphCode.toPlanarHomMixedCode) := by
    obtain ⟨machine⟩ := GraphCode.toPlanarHomMixedCode_polytime
    refine ⟨{ machine with outputsFun := ?_ }⟩
    intro g
    simpa only [id_eq] using machine.outputsFun g
  have hsource := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hunbit hgraph
  change FP graphCodeBits MixedCode.encoding
    (GraphCode.toPlanarHomMixedCode ∘ id) at hsource
  simpa only [Function.comp_def, id_eq] using hsource

/-- The planarity test has a standard polynomial-time binary machine on
every encoded public graph code. -/
theorem graphPlanarDecision_polytime :
    FP graphCodeBits BitEncoding.bool graphPlanarDecision := by
  have hdecision : FP MixedCode.encoding BitEncoding.bool
      (fun code => (decideAligned code).1) :=
    fp_decideAligned.comp
      (PairProjectionMachines.fp_fst
        BitEncoding.bool BitEncoding.bool.list)
  change FP graphCodeBits BitEncoding.bool
    (fun g => (decideAligned g.toPlanarHomMixedCode).1)
  exact graphToMixed_polytime.comp hdecision

/-- Check every edge endpoint against the unary vertex count. -/
def graphEndpointDecision (g : GraphCode) : Bool :=
  g.edges.all fun e =>
    decide (e.1 < g.vertices) && decide (e.2 < g.vertices)

/-- The endpoint decision accepts exactly the valid graph codes. -/
theorem graphEndpointDecision_iff_valid (g : GraphCode) :
    graphEndpointDecision g = true ↔ g.Valid := by
  constructor
  · intro h e
    change g.edges.all (fun edge =>
      decide (edge.1 < g.vertices) &&
        decide (edge.2 < g.vertices)) = true at h
    have hall : ∀ edge ∈ g.edges,
        edge.1 < g.vertices ∧ edge.2 < g.vertices := by
      intro edge he
      have hitem := (List.all_eq_true.mp h) edge he
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hitem
    simpa only [List.get_eq_getElem] using
      hall _ (List.get_mem _ _)
  · intro h
    change g.edges.all (fun edge =>
      decide (edge.1 < g.vertices) &&
        decide (edge.2 < g.vertices)) = true
    apply List.all_eq_true.mpr
    intro edge he
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    have hi := h i
    simpa only [Bool.and_eq_true, decide_eq_true_eq,
      List.get_eq_getElem] using hi

/-- The endpoint check is polynomial-time on all encoded public graph codes. -/
theorem graphEndpointDecision_polytime :
    FP graphCodeBits BitEncoding.bool graphEndpointDecision := by
  let edgeCode := BitEncoding.nat.prod
    (BitEncoding.nat.prod BitEncoding.nat)
  have hfirst : FP (BitEncoding.unaryNat.prod edgeCode)
      BitEncoding.nat
      (fun p => p.2.1) :=
    (PairProjectionMachines.fp_snd BitEncoding.unaryNat edgeCode).comp
      (PairProjectionMachines.fp_fst BitEncoding.nat
        (BitEncoding.nat.prod BitEncoding.nat))
  have hsecond : FP (BitEncoding.unaryNat.prod edgeCode)
      BitEncoding.nat
      (fun p => p.2.2.1) :=
    ((PairProjectionMachines.fp_snd BitEncoding.unaryNat edgeCode).comp
      (PairProjectionMachines.fp_snd BitEncoding.nat
        (BitEncoding.nat.prod BitEncoding.nat))).comp
      (PairProjectionMachines.fp_fst BitEncoding.nat BitEncoding.nat)
  have hcount : FP (BitEncoding.unaryNat.prod edgeCode)
      BitEncoding.unaryNat Prod.fst :=
    PairProjectionMachines.fp_fst _ _
  have htoNat : FP BitEncoding.unaryNat BitEncoding.nat
      (id : ℕ → ℕ) := by
    exact PlanarHom.UnaryNatConversionMachine.fp_conversion
  have hcountNat : FP (BitEncoding.unaryNat.prod edgeCode)
      BitEncoding.nat Prod.fst := hcount.comp htoNat
  have hleft := (hfirst.pair hcountNat).comp
    PlanarHom.BinaryArithmetic.fp_comparison
  have hright := (hsecond.pair hcountNat).comp
    PlanarHom.BinaryArithmetic.fp_comparison
  have hedge : FP (BitEncoding.unaryNat.prod edgeCode)
      BitEncoding.bool
      (fun p => decide (p.2.1 < p.1) &&
        decide (p.2.2.1 < p.1)) :=
    (hleft.pair hright).comp
      (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate
        (fun p => p.1 && p.2))
  have hmap := PlanarHom.ListContextMachines.fp_mapWithContext
    BitEncoding.unaryNat edgeCode BitEncoding.bool _ hedge
  have hall := hmap.comp PlanarHom.MultiGraph.Kasteleyn.fp_allBool
  have hsource : FP MixedCode.encoding BitEncoding.bool
      (fun code => code.edges.all fun e =>
        decide (e.1 < code.vertices) &&
          decide (e.2.1 < code.vertices)) := by
    have hp := (MixedCode.fp_vertices.pair MixedCode.fp_edges).comp hall
    exact hp.congr (fun code => by
      simp only [Function.comp_def, List.all_map, id_eq])
  change FP graphCodeBits BitEncoding.bool
    (fun g => g.edges.all fun e =>
      decide (e.1 < g.vertices) && decide (e.2 < g.vertices))
  convert graphToMixed_polytime.comp hsource using 1
  funext g
  simp only [GraphCode.toPlanarHomMixedCode,
    List.all_map, Function.comp_def]
  rfl

/-- Decide the complete promise on an encoded public graph code. -/
def graphPlanePromiseDecision (g : GraphCode) : Bool :=
  graphEndpointDecision g && graphPlanarDecision g

/-- The plane promise decision accepts a graph code exactly when it is valid and its graph is
    plane. -/
theorem graphPlanePromiseDecision_iff (g : GraphCode) :
    graphPlanePromiseDecision g = true ↔
      ∃ h : g.Valid, (g.toGraph h).IsPlane := by
  simp only [graphPlanePromiseDecision, Bool.and_eq_true,
    graphEndpointDecision_iff_valid]
  constructor
  · rintro ⟨hvalid, hplane⟩
    exact ⟨hvalid,
      (graphPlanarDecision_iff_isPlane g hvalid).mp hplane⟩
  · rintro ⟨hvalid, hplane⟩
    exact ⟨hvalid,
      (graphPlanarDecision_iff_isPlane g hvalid).mpr hplane⟩

/-- The full public graph promise is decidable in polynomial time on
canonical encodings of arbitrary graph codes. -/
theorem graphPlanePromiseDecision_polytime :
    FP graphCodeBits BitEncoding.bool graphPlanePromiseDecision := by
  have hpair := graphEndpointDecision_polytime.pair
    graphPlanarDecision_polytime
  change FP graphCodeBits BitEncoding.bool
    (fun g => graphEndpointDecision g && graphPlanarDecision g)
  exact hpair.comp
    (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate
      (fun p => p.1 && p.2))

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- On a plane graph input, the graph code encoding of the underlying code agrees with the public
    input encoding. -/
theorem graphCodeBits_encode_plane (input : PlaneGraphInput) :
    graphCodeBits.encode input.val = publicInputBits.encode input := rfl

end SymPlGH.GHStatement
