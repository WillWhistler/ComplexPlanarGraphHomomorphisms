module

public import SymPlGH.Problem.TwoSorted.TwoSortedOrdinaryPublicWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedEncodingProperties
public import SymPlGH.Problem.Rooted.RootedSelectedFiniteQuery
public import SymPlGH.Reduction.StructuredFiniteQueryPrecompose
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetMachine
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine

/-!
# Connected two-sorted block reduction

For a connected two-sorted plane graph with a left vertex, the declared
block value is the symmetric-block GH contribution whose root colour lies
in the left block. The public graph writer supplies the costed input map,
and the fixed selected-root polynomial supplies all oracle queries and
exact recovery.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

/-- The connected, left-rooted promise used by the root-colour reduction. -/
def ConnectedLeft (input : PlaneInput) : Prop :=
  0 < input.val.leftVertices ∧
    (input.toOrdinaryInput.val.toGraph
      (Classical.choose input.toOrdinaryInput.property)).Preconnected

/-- The plane inputs that are connected with a left vertex. -/
abbrev ConnectedLeftPlaneInput :=
  {input : PlaneInput // ConnectedLeft input}

/-- The bit encoding of `PlaneInput`. -/
def publicInputBits : SymPlGH.BitEncoding PlaneInput :=
  SymPlGH.Bridge.bitizedEncoding
    encodePlaneInput encodePlaneInput_injective

/-- The bit encoding of `ConnectedLeftPlaneInput`. -/
def connectedLeftPublicBits :
    SymPlGH.BitEncoding ConnectedLeftPlaneInput :=
  publicInputBits.restrict ConnectedLeft

def ordinaryPublicBits :
    SymPlGH.BitEncoding PlaneGraphInput :=
  SymPlGH.Bridge.bitizedEncoding
    PlanarCounting.Statement.encodePlaneGraphInput
    PlanarCounting.Statement.encodePlaneGraphInput_injective

/-- Bitized public two-sorted inputs write bitized ordinary public graph
words, before any connectedness or root-side promise is imposed. -/
theorem PlaneInput.toOrdinaryBitized_polytime :
    SymPlGH.Complexity.PolytimeComputable
      publicInputBits ordinaryPublicBits
      PlaneInput.toOrdinaryInput := by
  have hunbit :=
    SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneInput encodePlaneInput_injective
  have hwrite := PlaneInput.public_to_ordinaryPlane_polytime
  have hbit :=
    SymPlGH.Bridge.AlphabetMachine.bitizeOutputWitness
      PlanarCounting.Statement.encodePlaneGraphInput
      PlanarCounting.Statement.encodePlaneGraphInput_injective
  have hraw := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    (SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      ⟨hunbit⟩ hwrite) ⟨hbit⟩
  change SymPlGH.Complexity.PolytimeComputable
    publicInputBits ordinaryPublicBits
    (PlaneInput.toOrdinaryInput ∘ id) at hraw
  simpa only [Function.comp_id] using hraw

/-- The ordinary plane graph with its vertex-zero and connectedness
proofs; all proof fields are erased by its public bit encoding. -/
def ConnectedLeftPlaneInput.toConnectedOrdinary
    (input : ConnectedLeftPlaneInput) :
    ConnectedNonemptyPlaneGraphInput := by
  let ordinary := input.val.toOrdinaryInput
  have hnonempty : 0 < ordinary.val.vertices := by
    change 0 < input.val.val.leftVertices + input.val.val.rightVertices
    exact Nat.lt_of_lt_of_le input.property.1
      (Nat.le_add_right _ _)
  exact ⟨⟨ordinary, hnonempty⟩, input.property.2⟩

/-- A standard TM2 writes the bitized public ordinary GH query for
every connected left-rooted two-sorted input. -/
theorem ConnectedLeftPlaneInput.toConnectedOrdinary_polytime :
    SymPlGH.Complexity.PolytimeComputable
      connectedLeftPublicBits
      connectedNonemptyPublicBits
      ConnectedLeftPlaneInput.toConnectedOrdinary := by
  obtain ⟨machine⟩ := PlaneInput.toOrdinaryBitized_polytime
  exact ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := by
      intro input
      have hinput :
          connectedLeftPublicBits.encode input =
          publicInputBits.encode input.val := rfl
      have houtput :
          connectedNonemptyPublicBits.encode input.toConnectedOrdinary =
          ordinaryPublicBits.encode input.val.toOrdinaryInput := rfl
      simpa only [hinput, houtput] using
        machine.outputsFun input.val
  }⟩

/-- The program reading a connected left-rooted plane input as a connected nonempty ordinary input. -/
def ConnectedLeftPlaneInput.toConnectedOrdinaryProgram :
    Program ConnectedLeftPlaneInput
      ConnectedNonemptyPlaneGraphInput
      connectedLeftPublicBits connectedNonemptyPublicBits :=
  Program.ofPolytime connectedLeftPublicBits
    connectedNonemptyPublicBits
    ConnectedLeftPlaneInput.toConnectedOrdinary
    ConnectedLeftPlaneInput.toConnectedOrdinary_polytime

/-- The connected promise when the left shore is empty and the root
belongs to the right shore. -/
def ConnectedRight (input : PlaneInput) : Prop :=
  input.val.leftVertices = 0 ∧
    0 < input.val.rightVertices ∧
    (input.toOrdinaryInput.val.toGraph
      (Classical.choose input.toOrdinaryInput.property)).Preconnected

/-- The plane inputs that are connected with a right vertex. -/
abbrev ConnectedRightPlaneInput :=
  {input : PlaneInput // ConnectedRight input}

/-- The bit encoding of `ConnectedRightPlaneInput`. -/
def connectedRightPublicBits :
    SymPlGH.BitEncoding ConnectedRightPlaneInput :=
  publicInputBits.restrict ConnectedRight

/-- A connected right-rooted plane input as a connected nonempty ordinary input. -/
def ConnectedRightPlaneInput.toConnectedOrdinary
    (input : ConnectedRightPlaneInput) :
    ConnectedNonemptyPlaneGraphInput := by
  let ordinary := input.val.toOrdinaryInput
  have hnonempty : 0 < ordinary.val.vertices := by
    change 0 < input.val.val.leftVertices + input.val.val.rightVertices
    rw [input.property.1]
    simpa using input.property.2.1
  exact ⟨⟨ordinary, hnonempty⟩, input.property.2.2⟩

/-- Converting a connected right input to an ordinary input is polynomial-time computable. -/
theorem ConnectedRightPlaneInput.toConnectedOrdinary_polytime :
    SymPlGH.Complexity.PolytimeComputable
      connectedRightPublicBits
      connectedNonemptyPublicBits
      ConnectedRightPlaneInput.toConnectedOrdinary := by
  obtain ⟨machine⟩ := PlaneInput.toOrdinaryBitized_polytime
  exact ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := by
      intro input
      have hinput :
          connectedRightPublicBits.encode input =
          publicInputBits.encode input.val := rfl
      have houtput :
          connectedNonemptyPublicBits.encode input.toConnectedOrdinary =
          ordinaryPublicBits.encode input.val.toOrdinaryInput := rfl
      simpa only [hinput, houtput] using
        machine.outputsFun input.val
  }⟩

/-- The program reading a connected right-rooted plane input as a connected nonempty ordinary
    input. -/
def ConnectedRightPlaneInput.toConnectedOrdinaryProgram :
    Program ConnectedRightPlaneInput
      ConnectedNonemptyPlaneGraphInput
      connectedRightPublicBits connectedNonemptyPublicBits :=
  Program.ofPolytime connectedRightPublicBits
    connectedNonemptyPublicBits
    ConnectedRightPlaneInput.toConnectedOrdinary
    ConnectedRightPlaneInput.toConnectedOrdinary_polytime

/-- A connected host with at least one vertex has a valid root at
ordinary vertex zero, regardless of which shore it belongs to. -/
def ConnectedHostNonempty (input : PlaneInput) : Prop :=
  0 < input.val.leftVertices + input.val.rightVertices ∧
    (input.toOrdinaryInput.val.toGraph
      (Classical.choose input.toOrdinaryInput.property)).Preconnected

/-- The nonempty plane inputs with a connected host. -/
abbrev ConnectedHostNonemptyPlaneInput :=
  {input : PlaneInput // ConnectedHostNonempty input}

/-- The bit encoding of `ConnectedHostNonemptyPlaneInput`. -/
def connectedHostPublicBits :
    SymPlGH.BitEncoding ConnectedHostNonemptyPlaneInput :=
  publicInputBits.restrict ConnectedHostNonempty

/-- A nonempty plane input with connected host as a connected nonempty ordinary input. -/
def ConnectedHostNonemptyPlaneInput.toConnectedOrdinary
    (input : ConnectedHostNonemptyPlaneInput) :
    ConnectedNonemptyPlaneGraphInput :=
  ⟨⟨input.val.toOrdinaryInput, input.property.1⟩,
    input.property.2⟩

/-- Converting a nonempty connected host to an ordinary input is polynomial-time computable. -/
theorem ConnectedHostNonemptyPlaneInput.toConnectedOrdinary_polytime :
    SymPlGH.Complexity.PolytimeComputable
      connectedHostPublicBits
      connectedNonemptyPublicBits
      ConnectedHostNonemptyPlaneInput.toConnectedOrdinary := by
  obtain ⟨machine⟩ := PlaneInput.toOrdinaryBitized_polytime
  exact ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := by
      intro input
      have hinput :
          connectedHostPublicBits.encode input =
          publicInputBits.encode input.val := rfl
      have houtput :
          connectedNonemptyPublicBits.encode input.toConnectedOrdinary =
          ordinaryPublicBits.encode input.val.toOrdinaryInput := rfl
      simpa only [hinput, houtput] using
        machine.outputsFun input.val
  }⟩

/-- The program reading a nonempty plane input with connected host as a connected nonempty ordinary
    input. -/
def ConnectedHostNonemptyPlaneInput.toConnectedOrdinaryProgram :
    Program ConnectedHostNonemptyPlaneInput
      ConnectedNonemptyPlaneGraphInput
      connectedHostPublicBits connectedNonemptyPublicBits :=
  Program.ofPolytime connectedHostPublicBits
    connectedNonemptyPublicBits
    ConnectedHostNonemptyPlaneInput.toConnectedOrdinary
    ConnectedHostNonemptyPlaneInput.toConnectedOrdinary_polytime

/-- Both fixed shore-selected contributions have costed query and
recovery programs on one common connected nonempty source type. -/
def connectedHostSelectedFiniteQuery
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (side : Bool) :
    StructuredFiniteQuery
      connectedHostPublicBits
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (SymPlGH.Bridge.valueBitEncoding
        P.symmetricBlockPresentation.field.toValueCodecPresentation)
      (SymPlGH.Bridge.valueBitEncoding
        P.symmetricBlockPresentation.field.toValueCodecPresentation)
      (fun input : ConnectedHostNonemptyPlaneInput =>
        selectedRootedValueAtZero P.symmetricBlockPresentation
          (coloursOnSide leftColours rightColours side)
          input.toConnectedOrdinary)
      (value P.symmetricBlockPresentation) := by
  let R := selectedRootedFiniteQuery
    P.symmetricBlockPresentation
    (coloursOnSide leftColours rightColours side)
  let S := R.precomposeInput
    ConnectedHostNonemptyPlaneInput.toConnectedOrdinaryProgram
  exact S

/-- For every connected nonempty two-sorted host, the declared block
value is the selected-root contribution of the shore containing vertex
zero. Both selected sets are fixed by the rectangular block dimensions. -/
theorem connectedHost_bareValue_eq_selectedRooted
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : ConnectedHostNonemptyPlaneInput) :
    bareValue P input.val =
      if 0 < input.val.val.leftVertices then
        selectedRootedValueAtZero P.symmetricBlockPresentation
          (coloursOnSide leftColours rightColours false)
          input.toConnectedOrdinary
      else
        selectedRootedValueAtZero P.symmetricBlockPresentation
          (coloursOnSide leftColours rightColours true)
          input.toConnectedOrdinary := by
  by_cases hleft : 0 < input.val.val.leftVertices
  · simp only [hleft, ↓reduceIte]
    exact PlaneInput.bareValue_eq_rootLeftRestriction
      P input.val hleft input.property.2
  · have hzero : input.val.val.leftVertices = 0 := by omega
    have hright : 0 < input.val.val.rightVertices := by
      have htotal := input.property.1
      omega
    simp only [hleft, ↓reduceIte]
    exact PlaneInput.bareValue_eq_rootRightRestriction
      P input.val hzero hright input.property.2

end
end SymPlGH.TwoSorted
