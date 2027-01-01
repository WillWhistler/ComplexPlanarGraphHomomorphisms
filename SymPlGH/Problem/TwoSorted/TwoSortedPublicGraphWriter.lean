module

public import SymPlGH.Problem.TwoSorted.TwoSortedPublicEdgeList
public import SymPlGH.Bridge.PublicPairUnpacker.Run
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Bridge.Challenge.ChallengeNaturalMachine
public import SymPlGH.Complexity.Structured.ProductRouting
public import PlanarHom.LocalProgramBridge
public import PlanarHom.LocalUnaryRecode
public import PlanarHom.InputLengthMachine

/-!
# Public two-sorted GH graph words in numeric bits

The public word has two nested bracketed pairs. The first pair contains
the left unary shore size and the second pair; the second contains the
right unary shore size and the ordered edge list. Checked finite parsers
expose the three fields. Costed unary and edge-list recoders then write
the exact numeric graph code consumed by the shore-shift circuit.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

noncomputable section

private abbrev U := SymPlGH.unaryNatBitEncoding
private abbrev N := SymPlGH.natBitEncoding
private abbrev NN := SymPlGH.prodBitEncoding N N
private abbrev LNN := SymPlGH.listBitEncoding NN
private abbrev SourceBits :=
  SymPlGH.prodBitEncoding U
    (SymPlGH.prodBitEncoding U LNN)

private def edgeListWord (edges : List (ℕ × ℕ)) : List Alphabet :=
  encodeList (encodePair encodeNat encodeNat) edges

private theorem edgeListWord_injective : Function.Injective edgeListWord :=
  edgeCodeList_injective

private def innerWord (data : ℕ × List (ℕ × ℕ)) : List Alphabet :=
  encodePair encodeUnaryNat edgeListWord data

private theorem unary_no_comma (n : ℕ) (symbol : Alphabet)
    (h : symbol ∈ encodeUnaryNat n) : symbol ≠ .comma := by
  simp [encodeUnaryNat] at h
  simp [h.2]

private theorem innerWord_injective : Function.Injective innerWord :=
  SymPlGH.Statement.encodePair_injective_of_noComma
    encodeUnaryNat edgeListWord encodeUnaryNat_injective
    edgeListWord_injective (fun n => by
      intro h
      exact (unary_no_comma n _ h) rfl)

private abbrev unaryBits :=
  SymPlGH.Bridge.bitizedEncoding
    encodeUnaryNat encodeUnaryNat_injective

private abbrev edgeListBits :=
  SymPlGH.Bridge.bitizedEncoding
    edgeListWord edgeListWord_injective

private abbrev innerBits :=
  SymPlGH.Bridge.bitizedEncoding
    innerWord innerWord_injective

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
      (BitEncoding.ofLocal U) (id : ℕ → ℕ) := by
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
    ⟨hfirst⟩ publicEdgeList_to_numericFramed_polytime
  change FP (BitEncoding.ofLocal edgeListBits)
    (BitEncoding.ofLocal LNN)
    (id : List (ℕ × ℕ) → List (ℕ × ℕ)) at h
  exact h

private def unaryProgram : Program ℕ ℕ unaryBits U :=
  Program.ofPolytime unaryBits U id unaryBits_to_numeric

private def edgeListProgram :
    Program (List (ℕ × ℕ)) (List (ℕ × ℕ))
      edgeListBits LNN :=
  Program.ofPolytime edgeListBits LNN id edgeListBits_to_numeric

private theorem innerBits_to_pair :
    SymPlGH.Complexity.PolytimeComputable
      innerBits (SymPlGH.prodBitEncoding unaryBits edgeListBits)
      (id : (ℕ × List (ℕ × ℕ)) → (ℕ × List (ℕ × ℕ))) := by
  have hdecode :=
    SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      innerWord innerWord_injective
  have hpair :=
    SymPlGH.Bridge.PublicPairUnpacker.pairPolytimeWitness
      encodeUnaryNat edgeListWord
      encodeUnaryNat_injective edgeListWord_injective
      unary_no_comma
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨hdecode⟩ ⟨hpair⟩
  change SymPlGH.Complexity.PolytimeComputable
    innerBits (SymPlGH.prodBitEncoding unaryBits edgeListBits)
    (id : (ℕ × List (ℕ × ℕ)) → (ℕ × List (ℕ × ℕ))) at h
  exact h

private def innerProgram :
    Program (ℕ × List (ℕ × ℕ)) (ℕ × List (ℕ × ℕ))
      innerBits (SymPlGH.prodBitEncoding U LNN) :=
  (unaryProgram.parallel edgeListProgram).comp
    (Program.ofPolytime innerBits
      (SymPlGH.prodBitEncoding unaryBits edgeListBits)
      id innerBits_to_pair)

private theorem publicGraph_to_numericTuple_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodeUnaryNat innerWord)
      SourceBits.encode
      (id : (ℕ × (ℕ × List (ℕ × ℕ))) →
        (ℕ × (ℕ × List (ℕ × ℕ))))) := by
  have hpair :=
    SymPlGH.Bridge.PublicPairUnpacker.pairPolytimeWitness
      encodeUnaryNat innerWord
      encodeUnaryNat_injective innerWord_injective
      unary_no_comma
  have hnumeric := (unaryProgram.parallel innerProgram).polytime
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨hpair⟩ hnumeric
  change Nonempty (Turing.TM2ComputableInPolyTime
    (encodePair encodeUnaryNat innerWord)
    SourceBits.encode
    ((unaryProgram.parallel innerProgram).run ∘ id)) at h
  have hrun : (unaryProgram.parallel innerProgram).run = id := by
    funext data
    rcases data with ⟨left, right, edges⟩
    rfl
  simpa only [Function.comp_id, hrun] using h

/-- A standard polynomial-time TM2 parses the exact public two-sorted
graph word into the numeric graph encoding, preserving shore counts and
every ordered edge occurrence. -/
theorem GraphCode.public_to_numeric_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodeGraphCode graphNumericEncoding.encode
      (id : GraphCode → GraphCode)) := by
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
      encodePair encodeUnaryNat innerWord
        (graph.leftVertices, (graph.rightVertices, graph.edges)) =
      encodeGraphCode graph := rfl
  have houtput :
      SourceBits.encode
        (graph.leftVertices, (graph.rightVertices, graph.edges)) =
      graphNumericEncoding.encode graph := rfl
  simpa only [hinput, houtput, id_eq] using
    machine.outputsFun
      (graph.leftVertices, (graph.rightVertices, graph.edges))

/-- The public two-sorted graph word writes the numeric ordinary graph
code after adding shore sizes and shifting the right endpoints. -/
theorem GraphCode.public_to_ordinaryNumeric_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodeGraphCode ordinaryGraphNumericEncoding.encode
      GraphCode.toOrdinaryCode) := by
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    GraphCode.public_to_numeric_polytime
    GraphCode.toOrdinaryNumericProgram.polytime
  have hrun : GraphCode.toOrdinaryNumericProgram.run =
      GraphCode.toOrdinaryCode := by
    funext graph
    rfl
  simpa only [Function.comp_id, hrun] using h

end
end SymPlGH.TwoSorted
