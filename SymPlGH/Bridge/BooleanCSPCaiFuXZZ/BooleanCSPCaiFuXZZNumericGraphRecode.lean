module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZDoublePolygonNumericExact
public import SymPlGH.Problem.TwoSorted.TwoSortedOrdinaryPublicWriter

/-! The XZZ numeric graph printer uses the local framed TM2 codec.
This module pays for writing exactly the same ordered occurrence list in
the ordinary PlanarHom graph codec consumed by the public query writer. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

noncomputable section

private abbrev U := SymPlGH.unaryNatBitEncoding
private abbrev N := SymPlGH.natBitEncoding
private abbrev NN := SymPlGH.prodBitEncoding N N
private abbrev LNN := SymPlGH.listBitEncoding NN
private abbrev Payload := SymPlGH.prodBitEncoding U LNN
private abbrev SourcePair := BitEncoding.nat.prod BitEncoding.nat

/-- Rewriting the local graph codeword in the ordinary graph codec is a
standard-TM2 polynomial-time operation. It preserves every vertex count,
ordered edge, loop, parallel occurrence, and isolated vertex literally. -/
theorem xzzNumericGraph_to_planarHom_polytime :
    FP (BitEncoding.ofLocal xzzCapNumericGraphEncoding)
      GraphCode.encoding (id : GraphCode → GraphCode) := by
  let I := BitEncoding.ofLocal Payload
  have hvertices : FP I BitEncoding.unaryNat Prod.fst :=
    (FP.ofLocalProgram (projectFirst U LNN)).comp
      PlanarHom.SourceUnaryRecode.fp_recode
  have hedges : FP I SourcePair.list Prod.snd :=
    (FP.ofLocalProgram (projectSecond U LNN)).comp
      SymPlGH.TwoSorted.numericEdgeList_to_source
  have htuple := hvertices.pair hedges
  have hgraph : FP I GraphCode.encoding
      (fun payload : ℕ × List (ℕ × ℕ) =>
        (⟨payload.1, payload.2⟩ : GraphCode)) :=
    htuple.transportOutput (by intro payload; rfl)
  have h : FP (BitEncoding.ofLocal xzzCapNumericGraphEncoding)
      GraphCode.encoding
      ((fun payload : ℕ × List (ℕ × ℕ) =>
          (⟨payload.1, payload.2⟩ : GraphCode)) ∘
        (fun graph : GraphCode => (graph.vertices, graph.edges))) :=
    FP.transportInput
      (ea := BitEncoding.ofLocal xzzCapNumericGraphEncoding)
      (fun graph : GraphCode => (graph.vertices, graph.edges))
      (by intro graph; rfl) hgraph
  exact h.congr (by intro graph; cases graph; rfl)

/-- The actual paid recoder, with identity semantic action. -/
noncomputable def xzzNumericGraphToPlanarHomProgram :
    SymPlGH.Complexity.Structured.Program GraphCode GraphCode
      xzzCapNumericGraphEncoding GraphCode.encoding.toFinEncoding :=
  SymPlGH.Complexity.Structured.Program.ofPolytime
    _ _ id xzzNumericGraph_to_planarHom_polytime

/-- The recoding program to planar homomorphism codes is the identity. -/
@[simp] theorem xzzNumericGraphToPlanarHomProgram_run
    (graph : GraphCode) :
    xzzNumericGraphToPlanarHomProgram.run graph = graph := rfl

/-- The same numeric record can be written directly as the public
planar-counting graph word. The graph's endpoint list is unchanged. -/
theorem xzzNumericGraph_to_public_polytime :
    FP (BitEncoding.ofLocal xzzCapNumericGraphEncoding)
      (BitEncoding.ofLocal PlanarCounting.Statement.publicGraphBits)
      PlanarCounting.Statement.GraphCode.ofPlanarHomCode :=
  xzzNumericGraph_to_planarHom_polytime.comp
    PlanarCounting.Statement.planarHomGraph_to_publicBitized_polytime

/-- The polynomial-time program sending `graph` to
    `PlanarCounting.Statement.GraphCode.ofPlanarHomCode graph`. -/
noncomputable def xzzNumericGraphToPublicProgram :
    SymPlGH.Complexity.Structured.Program GraphCode
      PlanarCounting.Statement.GraphCode
      xzzCapNumericGraphEncoding
      PlanarCounting.Statement.publicGraphBits :=
  SymPlGH.Complexity.Structured.Program.ofPolytime
    _ _ PlanarCounting.Statement.GraphCode.ofPlanarHomCode
      xzzNumericGraph_to_public_polytime

/-- The recoding program to public graph codes converts a planar homomorphism code. -/
@[simp] theorem xzzNumericGraphToPublicProgram_run
    (graph : GraphCode) :
    xzzNumericGraphToPublicProgram.run graph =
      PlanarCounting.Statement.GraphCode.ofPlanarHomCode graph := rfl

end
end SymPlGH.Bridge
