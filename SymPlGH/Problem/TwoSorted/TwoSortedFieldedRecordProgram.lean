module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedEncoding
public import SymPlGH.Bridge.WrappedPairFirst
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Bridge.EncodedRecoveryProgram
public import SymPlGH.Problem.Planar.PlanarPottsSourceTableProgram
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Costed parsing of fielded two-sorted inputs

The official fielded word is a pair of wrapped words. The first holds the
plane graph; the second holds two nested vertex-indexed mark rows. The
depth-aware pair scanner separates them even though each word contains
internal commas. All returned words are exact bitized public encodings.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

noncomputable section

/-- Mark rows: one list of labels per vertex. -/
abbrev MarkRows := List (List ℕ)

/-- The public word of mark rows. -/
def encodeMarkRows (rows : MarkRows) : List Alphabet :=
  encodeList (encodeList encodeNat) rows

/-- The public word of a pair of mark rows. -/
def encodeMarkPair (rows : MarkRows × MarkRows) : List Alphabet :=
  encodePair encodeMarkRows encodeMarkRows rows

/-- The semantic record carried by the fielded public word. -/
def FieldedInput.publicRecord
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) :
    PlaneInput × (MarkRows × MarkRows) :=
  (input.graph,
    (List.ofFn (fun v => (input.leftMarks v).map Fin.val),
      List.ofFn (fun v => (input.rightMarks v).map Fin.val)))

/-- The encoding of a fielded input is the encoding of its public record. -/
@[simp] theorem encodeFieldedInput_eq_publicRecord
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P) :
    encodeFieldedInput P input =
      encodePair encodePlaneInput encodeMarkPair input.publicRecord :=
  rfl

/-- The public two-sorted graph code has one balanced outer bracket pair. -/
theorem wrapped_encodeTwoSortedPlaneInput
    (input : PlaneInput) :
    WrappedBracketWord (encodePlaneInput input) := by
  let graph := input.val
  have hleft : BracketWord (encodeUnaryNat graph.leftVertices) := by
    simpa [encodeUnaryNat] using
      BracketWord.bits (List.replicate graph.leftVertices true)
  have hright : BracketWord (encodeUnaryNat graph.rightVertices) := by
    simpa [encodeUnaryNat] using
      BracketWord.bits (List.replicate graph.rightVertices true)
  have hedge (edge : ℕ × ℕ) :
      BracketWord (encodePair encodeNat encodeNat edge) :=
    bracketWord_encodePair encodeNat encodeNat edge
      (bracketWord_encodeNat _) (bracketWord_encodeNat _)
  have hedges : BracketWord
      (encodeList (encodePair encodeNat encodeNat) graph.edges) := by
    apply bracketWord_encodeList
    intro edge _
    exact hedge edge
  have htail : BracketWord
      (encodePair encodeUnaryNat
        (encodeList (encodePair encodeNat encodeNat))
        (graph.rightVertices, graph.edges)) :=
    bracketWord_encodePair _ _ _ hright hedges
  change WrappedBracketWord
    (encodePair encodeUnaryNat
      (encodePair encodeUnaryNat
        (encodeList (encodePair encodeNat encodeNat)))
      (graph.leftVertices, (graph.rightVertices, graph.edges)))
  exact wrapped_encodePair _ _ _ hleft htail

/-- Encoded mark rows are wrapped bracket words. -/
theorem wrapped_encodeMarkRows (rows : MarkRows) :
    WrappedBracketWord (encodeMarkRows rows) := by
  apply wrapped_encodeList
  intro row _
  apply bracketWord_encodeList
  intro n _
  exact bracketWord_encodeNat n

/-- Encoded mark pairs are wrapped bracket words. -/
theorem wrapped_encodeMarkPair (rows : MarkRows × MarkRows) :
    WrappedBracketWord (encodeMarkPair rows) := by
  apply wrapped_encodePair
  · exact (wrapped_encodeMarkRows rows.1).bracket_word
  · exact (wrapped_encodeMarkRows rows.2).bracket_word

/-- The bit encoding of `FieldedInput P`. -/
def fieldedInputBits
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    SymPlGH.BitEncoding (FieldedInput P) :=
  bitizedEncoding (encodeFieldedInput P)
    (encodeFieldedInput_injective P)

/-- The bit encoding of `PlaneInput × (MarkRows × MarkRows)`. -/
def fieldedRecordBits :
    SymPlGH.BitEncoding
      (PlaneInput × (MarkRows × MarkRows)) :=
  SymPlGH.prodBitEncoding
    (bitizedEncoding encodePlaneInput encodePlaneInput_injective)
    (bitizedEncoding encodeMarkPair encodeMarkPair_injective)

/-- The bit encoding of `MarkRows`. -/
def markRowsBits : SymPlGH.BitEncoding MarkRows :=
  bitizedEncoding encodeMarkRows encodeNatRows_injective

def markRowBits : SymPlGH.BitEncoding (List ℕ) :=
  bitizedEncoding (encodeList encodeNat) encodeNatRow_injective

/-- The outer vertex-indexed mark list becomes a framed sequence of
public row words; each row retains its own nested delimiters. -/
def markRowsToFramedProgram :
    Program MarkRows MarkRows
      markRowsBits
      (SymPlGH.listBitEncoding markRowBits) := by
  have hwrapped (row : List ℕ) :
      WrappedBracketWord (encodeList encodeNat row) := by
    apply wrapped_encodeList
    intro n _
    exact bracketWord_encodeNat n
  have hphysical := (bitizedStatementListToFramedProgram
    (encodeList encodeNat) encodeNatRow_injective
    encodeNatRows_injective hwrapped).polytime
  have hpoly : SymPlGH.Complexity.PolytimeComputable
      markRowsBits (SymPlGH.listBitEncoding markRowBits)
      (id : MarkRows → MarkRows) := by
    change SymPlGH.Complexity.PolytimeComputable
      (bitizedEncoding
        (SymPlGH.Statement.encodeList (encodeList encodeNat))
        encodeNatRows_injective)
      (SymPlGH.listBitEncoding markRowBits) id at hphysical
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := id) (function := id) (raw := hphysical)
    · intro rows
      change encodeAlphabetWord
        (SymPlGH.Statement.encodeList
          (encodeList encodeNat) rows) =
        encodeAlphabetWord (encodeMarkRows rows)
      rfl
    · intro rows
      rfl
  exact Program.ofPolytime _ _ id hpoly

/-- Running `markRowsToFramedProgram` on `rows` returns `rows`. -/
@[simp] theorem markRowsToFramedProgram_run (rows : MarkRows) :
    markRowsToFramedProgram.run rows = rows := rfl

/-- Parse one public mark row into canonical framed binary naturals. -/
def markRowToCanonicalProgram :
    Program (List ℕ) (List ℕ)
      markRowBits
      (SymPlGH.listBitEncoding
        SymPlGH.natBitEncoding) := by
  have hraw :=
    SymPlGH.Problem.Potts.bitizedNaturalListToFramed.polytime
  have hpoly : SymPlGH.Complexity.PolytimeComputable
      markRowBits
      (SymPlGH.listBitEncoding
        SymPlGH.natBitEncoding)
      (id : List ℕ → List ℕ) := by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := id) (function := id) (raw := hraw)
    · intro row
      change encodeAlphabetWord
          (SymPlGH.Statement.encodeList
            SymPlGH.Statement.encodeNat row) =
        encodeAlphabetWord (encodeList encodeNat row)
      rfl
    · intro row
      rfl
  exact Program.ofPolytime _ _ id hpoly

/-- Running `markRowToCanonicalProgram` on `row` returns `row`. -/
@[simp] theorem markRowToCanonicalProgram_run
    (row : List ℕ) :
    markRowToCanonicalProgram.run row = row := rfl

/-- The nested public vertex-row word becomes a framed list of framed
canonical binary-natural lists. -/
def markRowsToCanonicalProgram :
    Program MarkRows MarkRows
      markRowsBits
      (SymPlGH.listBitEncoding
        (SymPlGH.listBitEncoding
          SymPlGH.natBitEncoding)) :=
  ((mapFramedList markRowToCanonicalProgram).comp
    markRowsToFramedProgram).transport id (by
      intro rows
      change rows.map id = rows
      simp)

/-- Running `markRowsToCanonicalProgram` on `rows` returns `rows`. -/
@[simp] theorem markRowsToCanonicalProgram_run
    (rows : MarkRows) :
    markRowsToCanonicalProgram.run rows = rows := rfl

/-- Split the two wrapped mark-row words at their outer comma. -/
def markPairToRowsProgram :
    Program (MarkRows × MarkRows) (MarkRows × MarkRows)
      (bitizedEncoding encodeMarkPair encodeMarkPair_injective)
      (SymPlGH.prodBitEncoding markRowsBits markRowsBits) := by
  have hinput : Nonempty (Turing.TM2ComputableInPolyTime
      (bitizedEncoding encodeMarkPair
        encodeMarkPair_injective).encode
      encodeMarkPair
      (id : MarkRows × MarkRows → MarkRows × MarkRows)) :=
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      encodeMarkPair encodeMarkPair_injective⟩
  have hsplit : Nonempty (Turing.TM2ComputableInPolyTime
      encodeMarkPair
      (SymPlGH.prodBitEncoding
        markRowsBits markRowsBits).encode
      (id : MarkRows × MarkRows → MarkRows × MarkRows)) := by
    have hword : encodeMarkPair =
        SymPlGH.Statement.encodePair
          encodeMarkRows encodeMarkRows := by
      funext rows
      cases rows
      rfl
    rw [hword]
    exact WrappedPairUnpacker.bothFields_polytime
      encodeMarkRows encodeMarkRows
      encodeNatRows_injective encodeNatRows_injective
      wrapped_encodeMarkRows wrapped_encodeMarkRows
  have hphysical :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      hinput hsplit
  have hpoly : SymPlGH.Complexity.PolytimeComputable
      (bitizedEncoding encodeMarkPair encodeMarkPair_injective)
      (SymPlGH.prodBitEncoding markRowsBits markRowsBits)
      (id : MarkRows × MarkRows → MarkRows × MarkRows) := by
    change Nonempty (Turing.TM2ComputableInPolyTime
      (bitizedEncoding encodeMarkPair
        encodeMarkPair_injective).encode
      (SymPlGH.prodBitEncoding
        markRowsBits markRowsBits).encode id)
    simpa only [Function.comp_id] using hphysical
  exact Program.ofPolytime _ _ id hpoly

/-- Running `markPairToRowsProgram` on `rows` returns `rows`. -/
@[simp] theorem markPairToRowsProgram_run
    (rows : MarkRows × MarkRows) :
    markPairToRowsProgram.run rows = rows := rfl

/-- A standard two-tape machine parses the exact fielded public word
into the graph word and two nested mark-row words. -/
def fieldedRecordProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program (FieldedInput P)
      (PlaneInput × (MarkRows × MarkRows))
      (fieldedInputBits P) fieldedRecordBits := by
  have hinput : Nonempty (Turing.TM2ComputableInPolyTime
      (fieldedInputBits P).encode (encodeFieldedInput P)
      (id : FieldedInput P → FieldedInput P)) :=
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      (encodeFieldedInput P) (encodeFieldedInput_injective P)⟩
  have hpair : Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodePlaneInput encodeMarkPair)
      fieldedRecordBits.encode
      (id : PlaneInput × (MarkRows × MarkRows) →
        PlaneInput × (MarkRows × MarkRows))) :=
    WrappedPairUnpacker.bothFields_polytime
      encodePlaneInput encodeMarkPair
      encodePlaneInput_injective encodeMarkPair_injective
      wrapped_encodeTwoSortedPlaneInput wrapped_encodeMarkPair
  let machine := Classical.choice hpair
  have hpulled : Nonempty (Turing.TM2ComputableInPolyTime
      (encodeFieldedInput P)
      fieldedRecordBits.encode
      (FieldedInput.publicRecord : FieldedInput P →
        PlaneInput × (MarkRows × MarkRows))) := by
    refine ⟨{ machine with outputsFun := ?_ }⟩
    intro input
    simpa only [encodeFieldedInput_eq_publicRecord,
      id_eq] using machine.outputsFun input.publicRecord
  have hphysical :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      hinput hpulled
  have hpoly : SymPlGH.Complexity.PolytimeComputable
      (fieldedInputBits P) fieldedRecordBits
      (FieldedInput.publicRecord : FieldedInput P →
        PlaneInput × (MarkRows × MarkRows)) := by
    change SymPlGH.Complexity.PolytimeComputable
      (fieldedInputBits P) fieldedRecordBits
      (FieldedInput.publicRecord ∘ id) at hphysical
    simpa only [Function.comp_id] using hphysical
  exact Program.ofPolytime _ _ FieldedInput.publicRecord hpoly

/-- Running `fieldedRecordProgram` on `input` returns `input.publicRecord`. -/
@[simp] theorem fieldedRecordProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P) :
    (fieldedRecordProgram P).run input = input.publicRecord := rfl

/-- The literal fielded input yields the graph and both mark rows in
separate bitized public fields at standard polynomial cost. -/
def fieldedSeparatedRecordProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program (FieldedInput P)
      (PlaneInput × (MarkRows × MarkRows))
      (fieldedInputBits P)
      (SymPlGH.prodBitEncoding
        (bitizedEncoding encodePlaneInput encodePlaneInput_injective)
        (SymPlGH.prodBitEncoding markRowsBits markRowsBits)) :=
  (markPairToRowsProgram.mapSecond
    (bitizedEncoding encodePlaneInput encodePlaneInput_injective)).comp
    (fieldedRecordProgram P)

/-- Running `fieldedSeparatedRecordProgram` on `input` returns `input.publicRecord`. -/
@[simp] theorem fieldedSeparatedRecordProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P) :
    (fieldedSeparatedRecordProgram P).run input =
      input.publicRecord := by
  change (input.publicRecord.1,
    markPairToRowsProgram.run input.publicRecord.2) =
      input.publicRecord
  rw [markPairToRowsProgram_run]

/-- Both vertex-indexed mark families become framed lists of exact public
row words; a later client may parse the natural labels inside each row. -/
def fieldedFramedRecordProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program (FieldedInput P)
      (PlaneInput × (MarkRows × MarkRows))
      (fieldedInputBits P)
      (SymPlGH.prodBitEncoding
        (bitizedEncoding encodePlaneInput encodePlaneInput_injective)
        (SymPlGH.prodBitEncoding
          (SymPlGH.listBitEncoding markRowBits)
          (SymPlGH.listBitEncoding markRowBits))) :=
  ((markRowsToFramedProgram.parallel
    markRowsToFramedProgram).mapSecond
      (bitizedEncoding encodePlaneInput
        encodePlaneInput_injective)).comp
    (fieldedSeparatedRecordProgram P)

/-- Running `fieldedFramedRecordProgram` on `input` returns `input.publicRecord`. -/
@[simp] theorem fieldedFramedRecordProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P) :
    (fieldedFramedRecordProgram P).run input =
      input.publicRecord := by
  change (input.publicRecord.1,
    (markRowsToFramedProgram.run input.publicRecord.2.1,
      markRowsToFramedProgram.run input.publicRecord.2.2)) =
        input.publicRecord
  simp only [markRowsToFramedProgram_run]

/-- The fielded public word yields the underlying plane graph together
with both typed-palette label tables as canonical nested numeric frames.
The `Fin` range certificates remain in the semantic input type. -/
def fieldedCanonicalRecordProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program (FieldedInput P)
      (PlaneInput × (MarkRows × MarkRows))
      (fieldedInputBits P)
      (SymPlGH.prodBitEncoding
        (bitizedEncoding encodePlaneInput encodePlaneInput_injective)
        (SymPlGH.prodBitEncoding
          (SymPlGH.listBitEncoding
            (SymPlGH.listBitEncoding
              SymPlGH.natBitEncoding))
          (SymPlGH.listBitEncoding
            (SymPlGH.listBitEncoding
              SymPlGH.natBitEncoding)))) :=
  ((markRowsToCanonicalProgram.parallel
    markRowsToCanonicalProgram).mapSecond
      (bitizedEncoding encodePlaneInput
        encodePlaneInput_injective)).comp
    (fieldedSeparatedRecordProgram P)

/-- The record program computes the public record of a fielded input. -/
@[simp] theorem fieldedCanonicalRecordProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P) :
    (fieldedCanonicalRecordProgram P).run input =
      input.publicRecord := by
  change (input.publicRecord.1,
    (markRowsToCanonicalProgram.run input.publicRecord.2.1,
      markRowsToCanonicalProgram.run input.publicRecord.2.2)) =
        input.publicRecord
  simp only [markRowsToCanonicalProgram_run]

/-- The underlying plane graph is physically extracted from the
fielded word, retaining all isolated vertices and ordered edges. -/
def fieldedGraphProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program (FieldedInput P) PlaneInput
      (fieldedInputBits P)
      (bitizedEncoding encodePlaneInput encodePlaneInput_injective) :=
  (projectFirst
    (bitizedEncoding encodePlaneInput encodePlaneInput_injective)
    (SymPlGH.prodBitEncoding markRowsBits markRowsBits)).comp
    (fieldedSeparatedRecordProgram P)

/-- The graph program reads the plane graph of a fielded input. -/
@[simp] theorem fieldedGraphProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P) :
    (fieldedGraphProgram P).run input = input.graph := by
  simp [fieldedGraphProgram, fieldedSeparatedRecordProgram_run,
    FieldedInput.publicRecord]

end
end SymPlGH.TwoSorted
