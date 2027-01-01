module

public import SymPlGH.Problem.Planar.PlanarHomEdgeWriter
public import SymPlGH.Bridge.ChallengeListReserializer.Run
public import SymPlGH.Bridge.Challenge.ChallengeNesting
public import SymPlGH.Complexity.Structured.FramedListMap
public import PlanarHom.SourceListRecode

/-!
# Physical GH edge-list conversion

The bracketed public edge list is scanned into a framed list of edge
words. Each entry is converted by the checked edge writer, then the
source list machine supplies the binary length header and escaped
records. Every step is a standard polynomial-time TM2.
-/

@[expose] public section

namespace PlanarCounting.Statement

open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

private def edgeWord (edge : ℕ × ℕ) : List Alphabet :=
  encodePair encodeNat encodeNat edge

private theorem edgeWord_injective : Function.Injective edgeWord := by
  apply SymPlGH.Statement.encodePair_injective_of_noComma
    encodeNat encodeNat encodeNat_injective encodeNat_injective
  intro source h
  simp [encodeNat] at h

private theorem edgeWord_wrapped (edge : ℕ × ℕ) :
    SymPlGH.Bridge.WrappedBracketWord (edgeWord edge) := by
  exact SymPlGH.Bridge.wrapped_encodePair
    encodeNat encodeNat edge
    (SymPlGH.Bridge.bracketWord_encodeNat edge.1)
    (SymPlGH.Bridge.bracketWord_encodeNat edge.2)

private noncomputable abbrev edgeBitized :=
  SymPlGH.Bridge.bitizedEncoding edgeWord edgeWord_injective

abbrev PlanarHomEdgeListWriter.tripleBits :=
  BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)
open PlanarHomEdgeListWriter

private theorem edgeBitized_to_triple :
    FP (BitEncoding.ofLocal edgeBitized) tripleBits
      (fun edge : ℕ × ℕ => (edge.1, (edge.2, 0))) := by
  have hfirst :=
    SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      edgeWord edgeWord_injective
  have hsecond := publicEdge_to_planarHomMixed_polytime
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨hfirst⟩ hsecond
  change Nonempty (Turing.TM2ComputableInPolyTime
    edgeBitized.encode tripleBits.encode
    ((fun edge : ℕ × ℕ => (edge.1, (edge.2, 0))) ∘ id)) at h
  change Nonempty (Turing.TM2ComputableInPolyTime
    edgeBitized.encode tripleBits.encode
    (fun edge : ℕ × ℕ => (edge.1, (edge.2, 0))))
  simpa only [Function.comp_def, id_eq] using h

private noncomputable def edgeProgram :
    Program (ℕ × ℕ) (ℕ × (ℕ × ℕ))
      edgeBitized tripleBits.toFinEncoding :=
  edgeBitized_to_triple.toLocalProgram
    tripleBits.toFinEncoding (by intro _; rfl)

private noncomputable def edgeListProgram :
    Program (List (ℕ × ℕ)) (List (ℕ × (ℕ × ℕ)))
      (SymPlGH.listBitEncoding edgeBitized)
      tripleBits.list.toFinEncoding :=
  (PlanarHom.SourceListRecode.program tripleBits).comp
    (mapFramedList edgeProgram)

/-- A standard polynomial-time TM2 writes the exact source-code list of
mixed edge records, including the binary count and every occurrence. -/
theorem publicEdgeList_to_planarHomMixed_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeList (encodePair encodeNat encodeNat))
      tripleBits.list.encode
      (fun edges : List (ℕ × ℕ) =>
        edges.map fun edge => (edge.1, (edge.2, 0)))) := by
  have hfirst :=
    SymPlGH.Bridge.ListReserializer.encodedWrappedListWitness
      edgeWord edgeWord_injective edgeWord_wrapped
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨hfirst⟩ edgeListProgram.polytime
  change Nonempty (Turing.TM2ComputableInPolyTime
    (encodeList (encodePair encodeNat encodeNat))
    tripleBits.list.encode
    (edgeListProgram.run ∘ id)) at h
  have hrun : edgeListProgram.run =
      (fun edges : List (ℕ × ℕ) =>
        edges.map fun edge => (edge.1, (edge.2, 0))) := by
    funext edges
    change (PlanarHom.SourceListRecode.program tripleBits).run
      ((mapFramedList edgeProgram).run edges) = _
    rw [PlanarHom.SourceListRecode.program_run, mapFramedList_run]
    apply List.map_congr_left
    intro edge _
    exact FP.toLocalProgram_run
      tripleBits.toFinEncoding edgeBitized_to_triple
      (by intro _; rfl) edge
  simpa only [Function.comp_def, id_eq, hrun] using h

end PlanarCounting.Statement
