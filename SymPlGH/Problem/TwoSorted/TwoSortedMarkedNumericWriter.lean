module

public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedNumeric
public import SymPlGH.Problem.TwoSorted.TwoSortedOrdinaryPublicWriter
public import PlanarHom.SourceUnaryRecode
public import PlanarHom.ListMapMachines
public import PlanarHom.ListContextMachines
public import PlanarHom.ListReverseMachines
public import PlanarHom.UnaryRangeMachines
public import PlanarHom.BinarySubtractionMachine

/-!
# Costed intrinsic-shore writer

The numeric two-sorted public fields are sufficient to write every
reserved shore record, the shifted binary edge row, and the unary
vertex header in the source mixed-code encoding.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open PairProjectionMachines
open SymPlGH.Complexity.Structured

noncomputable section

private abbrev U := SymPlGH.unaryNatBitEncoding
private abbrev N := SymPlGH.natBitEncoding
private abbrev NN := SymPlGH.prodBitEncoding N N
private abbrev LNN := SymPlGH.listBitEncoding NN
private abbrev SourceBits :=
  SymPlGH.prodBitEncoding U
    (SymPlGH.prodBitEncoding U LNN)
private abbrev Source := BitEncoding.ofLocal SourceBits
private abbrev NatBits := BitEncoding.nat
private abbrev PairBits := NatBits.prod NatBits
private abbrev EdgeBits := NatBits.prod (NatBits.prod NatBits)

private def tupleGraph
    (p : ℕ × (ℕ × List (ℕ × ℕ))) : GraphCode :=
  ⟨p.1, p.2.1, p.2.2⟩

private theorem fp_shoreRecord :
    FP PairBits PairBits
      (fun p : ℕ × ℕ =>
        (p.2, if p.2 < p.1 then 0 else 1)) := by
  let first := fp_fst NatBits NatBits
  let second := fp_snd NatBits NatBits
  let less := (second.pair first).comp
    PlanarHom.BinaryArithmetic.fp_comparison
  let tag := less.ite
    (fp_const PairBits NatBits 0)
    (fp_const PairBits NatBits 1)
  exact (second.pair tag).congr (by intro p; rfl)

private theorem fp_markedTuple :
    FP Source MixedCode.encoding
      (fun p : ℕ × (ℕ × List (ℕ × ℕ)) =>
        (tupleGraph p).numericMarkedCode) := by
  let localLeft :=
    FP.ofLocalProgram
      (projectFirst U (SymPlGH.prodBitEncoding U LNN))
  let localTail :=
    FP.ofLocalProgram
      (projectSecond U (SymPlGH.prodBitEncoding U LNN))
  let localRight := localTail.comp
    (FP.ofLocalProgram (projectFirst U LNN))
  let left := localLeft.comp PlanarHom.SourceUnaryRecode.fp_recode
  let right := localRight.comp PlanarHom.SourceUnaryRecode.fp_recode
  let total := (left.pair right).comp
    PlanarHom.UnaryPolynomialMachines.fp_add
  let range := (total.comp PlanarHom.UnaryRangeMachines.fp_range).comp
    (PlanarHom.ListReverseMachines.fp_reverse NatBits)
  let leftBinary := left.comp
    PlanarHom.UnaryNatConversionMachine.fp_conversion
  let unaries := (leftBinary.pair range).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext
      NatBits NatBits PairBits _ fp_shoreRecord)
  let ordinary : FP (BitEncoding.ofLocal graphNumericEncoding)
      PlanarHom.Complexity.GraphCode.encoding
      (fun g : GraphCode => g.toOrdinaryCode.toPlanarHomCode) :=
    (FP.ofLocalProgram GraphCode.toOrdinaryNumericProgram).comp
      ordinaryNumeric_to_planarHom_polytime
  let graph : FP Source PlanarHom.Complexity.GraphCode.encoding
      (fun p => (tupleGraph p).toOrdinaryCode.toPlanarHomCode) :=
    FP.transportInput tupleGraph (by intro p; rfl) ordinary
  let vertices := graph.comp PlanarHom.Complexity.GraphCode.fp_vertices
  let plainEdges := graph.comp PlanarHom.Complexity.GraphCode.fp_edges
  let labelEdge : FP PairBits EdgeBits
      (fun ends : ℕ × ℕ => (ends.1, (ends.2, 0))) :=
    (fp_fst NatBits NatBits).pair
      ((fp_snd NatBits NatBits).pair
        (fp_const PairBits NatBits 0))
  let edges := plainEdges.comp
    (PlanarHom.ListMapMachines.fp_map PairBits EdgeBits _ labelEdge)
  exact (vertices.pair (edges.pair unaries)).transportOutput (by
    intro p
    simp [GraphCode.numericMarkedCode, tupleGraph,
      GraphCode.toOrdinaryCode,
      PlanarCounting.Statement.GraphCode.toPlanarHomCode,
      MixedCode.encoding, BitEncoding.retract,
      BitEncoding.prod, BitEncoding.list, Function.comp_def]
    rfl)

/-- The numeric two-sorted graph word writes the exact intrinsic shore
mixed code at polynomial cost. -/
theorem GraphCode.numeric_to_markedMixed_polytime :
    FP (BitEncoding.ofLocal graphNumericEncoding)
      MixedCode.encoding GraphCode.numericMarkedCode := by
  have h := FP.transportInput
    (ea := BitEncoding.ofLocal graphNumericEncoding)
    (fun g : GraphCode =>
      (g.leftVertices, (g.rightVertices, g.edges)))
    (by intro g; rfl) fp_markedTuple
  exact h.congr (by intro g; cases g; rfl)

/-- The public two-sorted graph word writes the exact mixed code with
intrinsic shore records in standard polynomial time. -/
theorem GraphCode.public_to_markedMixed_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodeGraphCode MixedCode.encoding.encode
      GraphCode.numericMarkedCode) := by
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    GraphCode.public_to_numeric_polytime
    GraphCode.numeric_to_markedMixed_polytime
  change Nonempty (Turing.TM2ComputableInPolyTime
    encodeGraphCode MixedCode.encoding.encode
    GraphCode.numericMarkedCode) at h
  exact h

/-- The same writer on promised plane inputs charges every shore record
to its original public vertex count. -/
theorem PlaneInput.public_to_markedMixed_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneInput MixedCode.encoding.encode
      PlaneInput.markedMixedCode) := by
  obtain ⟨machine⟩ := GraphCode.public_to_markedMixed_polytime
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro input
  simpa only [encodePlaneInput,
    input.numericMarkedCode_eq_markedMixedCode] using
      machine.outputsFun input.val

end
end SymPlGH.TwoSorted
