module

public import SymPlGH.Problem.Planar.PlanarHomEdgeListWriter
public import SymPlGH.Problem.Planar.PlanarHomAnswerWriter
public import SymPlGH.Statement.PlanarCountingEncodingProperties
public import SymPlGH.Bridge.Challenge.ChallengeNaturalMachine
public import PlanarHom.InputLengthMachine

/-!
# Physical GH graph-input conversion

The public `Γ′` graph word is a pair of a unary vertex row and a
bracketed edge list. The finite pair unpacker exposes those fields.
The unary word is retagged as source bits; the edge list is printed by
the proved list writer; source pairing adds the empty unary-occurrence
list. The resulting standard TM2 writes exactly the promised one-label
mixed graph word.
-/

@[expose] public section

namespace PlanarCounting.Statement

open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

private def publicEdgesWord (edges : List (ℕ × ℕ)) : List Alphabet :=
  encodeList (encodePair encodeNat encodeNat) edges

private theorem publicEdgesWord_injective :
    Function.Injective publicEdgesWord := by
  exact edgeCodeList_injective

private noncomputable abbrev vertexBits :=
  SymPlGH.Bridge.bitizedEncoding
    encodeUnaryNat encodeUnaryNat_injective

private noncomputable abbrev edgesBits :=
  SymPlGH.Bridge.bitizedEncoding
    publicEdgesWord publicEdgesWord_injective

private abbrev tripleBits :=
  BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)

private abbrev unaryRecordBits :=
  (BitEncoding.nat.prod BitEncoding.nat).list

private abbrev graphTupleBits :=
  BitEncoding.unaryNat.prod
    (tripleBits.list.prod unaryRecordBits)

private theorem publicUnary_to_source_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodeUnaryNat BitEncoding.unaryNat.encode
      (id : ℕ → ℕ)) := by
  let machine := SymPlGH.Bridge.decodeBitsPolytimeWitness
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro n
  simpa [encodeUnaryNat, SymPlGH.Statement.encodeBits,
    BitEncoding.unaryNat,
    PlanarHom.InputLengthMachine.unary_eq_replicate] using
    machine.outputsFun (List.replicate n true)

private theorem vertexBits_to_source :
    FP (BitEncoding.ofLocal vertexBits) BitEncoding.unaryNat
      (id : ℕ → ℕ) := by
  have hfirst :=
    SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodeUnaryNat encodeUnaryNat_injective
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨hfirst⟩ publicUnary_to_source_polytime
  change Nonempty (Turing.TM2ComputableInPolyTime
    vertexBits.encode BitEncoding.unaryNat.encode
    (id : ℕ → ℕ)) at h
  exact h

private theorem edgesBits_to_source :
    FP (BitEncoding.ofLocal edgesBits) tripleBits.list
      (fun edges : List (ℕ × ℕ) =>
        edges.map fun edge => (edge.1, (edge.2, 0))) := by
  have hfirst :=
    SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      publicEdgesWord publicEdgesWord_injective
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨hfirst⟩ publicEdgeList_to_planarHomMixed_polytime
  change Nonempty (Turing.TM2ComputableInPolyTime
    edgesBits.encode tripleBits.list.encode
    ((fun edges : List (ℕ × ℕ) =>
      edges.map fun edge => (edge.1, (edge.2, 0))) ∘ id)) at h
  change Nonempty (Turing.TM2ComputableInPolyTime
    edgesBits.encode tripleBits.list.encode
    (fun edges : List (ℕ × ℕ) =>
      edges.map fun edge => (edge.1, (edge.2, 0))))
  simpa only [Function.comp_def, id_eq] using h

private theorem bitizedGraph_to_sourceTuple :
    FP (BitEncoding.ofLocal
      (SymPlGH.prodBitEncoding vertexBits edgesBits))
      graphTupleBits
      (fun p : ℕ × List (ℕ × ℕ) =>
        (p.1, (p.2.map (fun edge =>
          (edge.1, (edge.2, 0))), []))) := by
  let E := BitEncoding.ofLocal
    (SymPlGH.prodBitEncoding vertexBits edgesBits)
  have hvertices : FP E BitEncoding.unaryNat Prod.fst :=
    (FP.ofLocalProgram (projectFirst vertexBits edgesBits)).comp
      vertexBits_to_source
  have hedges : FP E tripleBits.list
      (fun p : ℕ × List (ℕ × ℕ) =>
        p.2.map fun edge => (edge.1, (edge.2, 0))) :=
    (FP.ofLocalProgram (projectSecond vertexBits edgesBits)).comp
      edgesBits_to_source
  have hunaries : FP E unaryRecordBits
      (fun _ : ℕ × List (ℕ × ℕ) => []) :=
    fp_const E unaryRecordBits []
  exact hvertices.pair (hedges.pair hunaries)

private theorem publicGraph_to_sourceTuple_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodeUnaryNat publicEdgesWord)
      graphTupleBits.encode
      (fun p : ℕ × List (ℕ × ℕ) =>
        (p.1, (p.2.map (fun edge =>
          (edge.1, (edge.2, 0))), [])))) := by
  have hpair :=
    SymPlGH.Bridge.PublicPairUnpacker.pairPolytimeWitness
      encodeUnaryNat publicEdgesWord
      encodeUnaryNat_injective publicEdgesWord_injective
      (by
        intro source symbol h
        simp [encodeUnaryNat] at h
        simp [h.2])
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨hpair⟩ bitizedGraph_to_sourceTuple
  change Nonempty (Turing.TM2ComputableInPolyTime
    (encodePair encodeUnaryNat publicEdgesWord)
    graphTupleBits.encode
    ((fun p : ℕ × List (ℕ × ℕ) =>
      (p.1, (p.2.map (fun edge =>
        (edge.1, (edge.2, 0))), []))) ∘ id)) at h
  simpa only [Function.comp_def, id_eq] using h

/-- Standard polynomial-time TM2 writer from every public raw GH graph
code to the exact one-label PlanarHom mixed-code word. -/
theorem GraphCode.toPlanarHomMixedCode_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodeGraphCode
      (fun g : GraphCode =>
        MixedCode.encoding.encode g.toPlanarHomMixedCode)
      (id : GraphCode → GraphCode)) := by
  obtain ⟨machine⟩ := publicGraph_to_sourceTuple_polytime
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro g
  have hinput : encodePair encodeUnaryNat publicEdgesWord
      (g.vertices, g.edges) = encodeGraphCode g := rfl
  have houtput : graphTupleBits.encode
      (g.vertices,
        (g.edges.map (fun edge => (edge.1, (edge.2, 0))),
          ([] : List (ℕ × ℕ)))) =
      MixedCode.encoding.encode g.toPlanarHomMixedCode := rfl
  simpa only [hinput, houtput, id_eq] using
    machine.outputsFun (g.vertices, g.edges)

/-- The same physical machine writes the promised source word for public
plane inputs; planarity proofs add no bytes. -/
theorem PlaneGraphInput.toPlanarHomMixedInput_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput
      (MixedCode.encoding.restrict
        (MixedCode.PlanarValid 1 0)).encode
      PlaneGraphInput.toPlanarHomMixedInput) := by
  obtain ⟨machine⟩ := GraphCode.toPlanarHomMixedCode_polytime
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro input
  simpa [encodePlaneGraphInput,
    PlaneGraphInput.toPlanarHomMixedInput,
    PlanarHom.Complexity.BitEncoding.restrict] using
    machine.outputsFun input.val

end PlanarCounting.Statement
