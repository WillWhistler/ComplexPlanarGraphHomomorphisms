module

public import SymPlGH.Problem.Planar.PlanarPottsPolynomial
public import SymPlGH.Bridge.Challenge.ChallengeFramedEncoding
public import SymPlGH.Bridge.Challenge.ChallengeNaturalListSerializer
public import SymPlGH.Bridge.ChallengeRecoveryPairMachine.Run
public import SymPlGH.Bridge.Challenge.ChallengeGenericListAdapters
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetMachine
public import SymPlGH.Complexity.Structured.FramedListPrefixRange
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.TM2.BitListFramer
public import SymPlGH.Complexity.TM2.OutputSize

/-!
# Input-paid Potts interpolation queries

The map's public word itself pays for the number of samples. A finite
machine frames each of its physical bits; the generic list enumerator
creates one natural index per frame and one final index. The retained-row
host then pairs each index with the unchanged planar map. The exact
algebraic reduction lives in `PlanarPottsPolynomial`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Three-bit Boolean representation of the anchor's injective public
map word. -/
noncomputable abbrev pottsInputBitEncoding :
    BitEncoding PlanarPottsInput :=
  bitizedEncoding encodePlanarPottsInput
    encodePlanarPottsInput_injective

/-- Reinterpret the complete encoded map as a raw Boolean word. This is
an exact representation transport of the identity TM2. -/
noncomputable def pottsInputWordProgram :
    Program PlanarPottsInput (List Bool)
      pottsInputBitEncoding bitstringEncoding :=
  Program.ofPolytime pottsInputBitEncoding bitstringEncoding
    (fun input => pottsInputBitEncoding.encode input) (by
      apply PolytimeComputable.transport_encoding
        (inputMap := fun input : PlanarPottsInput =>
          pottsInputBitEncoding.encode input)
        (function := fun input : PlanarPottsInput =>
          pottsInputBitEncoding.encode input)
        (raw := identity_polytime bitstringEncoding)
      · intro input
        rfl
      · intro input
        rfl)

/-- The input word program encodes the input. -/
@[simp] theorem pottsInputWordProgram_run
    (input : PlanarPottsInput) :
    pottsInputWordProgram.run input =
      pottsInputBitEncoding.encode input :=
  rfl

/-- Frame the raw input bits with one physical list entry per bit. -/
noncomputable def pottsBitFramer :
    Program (List Bool) (List Bool)
      bitstringEncoding
      (listBitEncoding boolBitEncoding) :=
  Program.ofPolytime bitstringEncoding
    (listBitEncoding boolBitEncoding) id
    TM2BitListFramer.polytime

/-- Consecutive nonnegative sample weights through the map-word bit
length. No arithmetic value controls the number of emitted frames. -/
noncomputable def pottsWordSampleIndices :
    Program PlanarPottsInput (List ℕ)
      pottsInputBitEncoding
      (listBitEncoding natBitEncoding) :=
  (framedRangeSucc boolBitEncoding).comp
    (pottsBitFramer.comp pottsInputWordProgram)

/-- The sample indices program lists the indices of the samples. -/
@[simp] theorem pottsWordSampleIndices_run
    (input : PlanarPottsInput) :
    pottsWordSampleIndices.run input =
      List.range (planarPottsWordSampleCount input) := by
  simp [pottsWordSampleIndices, pottsBitFramer,
    planarPottsWordSampleCount, pottsInputBitEncoding]

end SymPlGH.Bridge
