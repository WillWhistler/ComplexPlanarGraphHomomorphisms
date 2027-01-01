module

public import SymPlGH.Problem.BicycleGramBridge
public import SymPlGH.Algorithm.Pfaffian.NumericGraphIncidenceRowsProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicEdgeList
public import SymPlGH.Bridge.PublicPairUnpacker.Run
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Bridge.Challenge.ChallengeNaturalMachine
public import PlanarHom.LocalProgramBridge
public import PlanarHom.LocalUnaryRecode
public import PlanarHom.InputLengthMachine

/-!
# Public-word writer for the GH Laplacian rows

The public GH input is a bracketed pair of a unary vertex count and an
ordered edge list. The checked parsers and numeric incidence writer print
the Boolean Laplacian rows in polynomial time in that exact public word.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

noncomputable section

abbrev U_publicLaplacianRowsWriter := SymPlGH.unaryNatBitEncoding
abbrev N_publicLaplacianRowsWriter := SymPlGH.natBitEncoding
abbrev PublicLaplacianRowsWriter.NN := SymPlGH.prodBitEncoding N_publicLaplacianRowsWriter N_publicLaplacianRowsWriter
open PublicLaplacianRowsWriter
abbrev PublicLaplacianRowsWriter.LNN := SymPlGH.listBitEncoding NN
abbrev PublicLaplacianRowsWriter.GraphBits := SymPlGH.prodBitEncoding U_publicLaplacianRowsWriter LNN

private def edgeListWord (edges : List (ℕ × ℕ)) : List Alphabet :=
  encodeList (encodePair encodeNat encodeNat) edges

private theorem edgeListWord_injective :
    Function.Injective edgeListWord := edgeCodeList_injective

private theorem unary_no_comma (n : ℕ) (symbol : Alphabet)
    (h : symbol ∈ encodeUnaryNat n) : symbol ≠ .comma := by
  simp [encodeUnaryNat] at h
  simp [h.2]

private abbrev unaryBits :=
  SymPlGH.Bridge.bitizedEncoding
    encodeUnaryNat encodeUnaryNat_injective

private abbrev edgeListBits :=
  SymPlGH.Bridge.bitizedEncoding
    edgeListWord edgeListWord_injective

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

private theorem unaryBits_to_numeric :
    FP (BitEncoding.ofLocal unaryBits)
      (BitEncoding.ofLocal U_publicLaplacianRowsWriter) (id : ℕ → ℕ) := by
  have hfirst :=
    SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodeUnaryNat encodeUnaryNat_injective
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨hfirst⟩ publicUnary_to_source_polytime
  have hsource : FP (BitEncoding.ofLocal unaryBits)
      BitEncoding.unaryNat (id : ℕ → ℕ) := by
    change Nonempty (Turing.TM2ComputableInPolyTime
      unaryBits.encode BitEncoding.unaryNat.encode
      (id : ℕ → ℕ)) at h
    exact h
  simpa only [Function.comp_id] using
    hsource.comp PlanarHom.LocalUnaryRecode.fp_recode

private theorem edgeListBits_to_numeric :
    FP (BitEncoding.ofLocal edgeListBits)
      (BitEncoding.ofLocal LNN)
      (id : List (ℕ × ℕ) → List (ℕ × ℕ)) := by
  have hfirst :=
    SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      edgeListWord edgeListWord_injective
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨hfirst⟩ SymPlGH.TwoSorted.publicEdgeList_to_numericFramed_polytime
  change FP (BitEncoding.ofLocal edgeListBits)
    (BitEncoding.ofLocal LNN)
    (id : List (ℕ × ℕ) → List (ℕ × ℕ)) at h
  exact h

private def unaryProgram : Program ℕ ℕ unaryBits U_publicLaplacianRowsWriter :=
  Program.ofPolytime unaryBits U_publicLaplacianRowsWriter id unaryBits_to_numeric

private def edgeListProgram :
    Program (List (ℕ × ℕ)) (List (ℕ × ℕ))
      edgeListBits LNN :=
  Program.ofPolytime edgeListBits LNN id edgeListBits_to_numeric

private theorem publicGraph_to_numericTuple_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodeUnaryNat edgeListWord)
      GraphBits.encode
      (id : (ℕ × List (ℕ × ℕ)) →
        (ℕ × List (ℕ × ℕ)))) := by
  have hpair :=
    SymPlGH.Bridge.PublicPairUnpacker.pairPolytimeWitness
      encodeUnaryNat edgeListWord
      encodeUnaryNat_injective edgeListWord_injective
      unary_no_comma
  have hnumeric := (unaryProgram.parallel edgeListProgram).polytime
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨hpair⟩ hnumeric
  change Nonempty (Turing.TM2ComputableInPolyTime
    (encodePair encodeUnaryNat edgeListWord)
    GraphBits.encode
    ((unaryProgram.parallel edgeListProgram).run ∘ id)) at h
  have hrun : (unaryProgram.parallel edgeListProgram).run = id := by
    funext data
    cases data
    rfl
  simpa only [Function.comp_id, hrun] using h

/-- The exact public graph word writes its unary/framed numeric graph tuple. -/
theorem publicGraph_to_numericTuple :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodeGraphCode GraphBits.encode
      (fun graph : PlanarCounting.Statement.GraphCode =>
        (graph.vertices, graph.edges))) := by
  obtain ⟨machine⟩ := publicGraph_to_numericTuple_polytime
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro graph
  have hinput :
      encodePair encodeUnaryNat edgeListWord
        (graph.vertices, graph.edges) =
      encodeGraphCode graph := rfl
  simpa only [hinput, id_eq] using
    machine.outputsFun (graph.vertices, graph.edges)

end
end SymPlGH.GHStatement
