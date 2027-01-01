module

public import SymPlGH.Problem.BlackFace.BlackFaceExteriorLocalAddresses
public import SymPlGH.Problem.BlackFace.BlackFaceSignedEdgeRank
public import SymPlGH.Problem.BlackFace.BlackFaceEvenPublicSeed
public import SymPlGH.Source.Numeric.NumericCheckerboardMoveTotal

/-!
# Run the rooted move selector on an encoded marked graph

The numerical seed and computed plane rotation use the original
edge-occurrence order. The two colours come from the actual shore
of each dart and from the computed face assignment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Medial
open scoped Classical

/-- The printed checkerboard and original shores colour the actual
public map, even when a face visits a vertex more than once. -/
def publicBlockCheckerboardColouring (input : PlaneInput)
    (well : (publicBlockFaceMap input).WellFormed)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 =
      true) :
    ((publicBlockFaceMap input).componentPermutationSystem well).CheckerboardColouring := by
  let map := publicBlockFaceMap input
  let shore := fun d => shoreSide (publicBlockFaceHost input d)
  have sound := computedCheckerboardBit_sound map success
  have across (d : Fin map.dartCount) : shore (map.pairing d) = !(shore d) := by
    obtain ⟨⟨edge, side⟩, rfl⟩ := (publicOldDartChart input).surjective d
    change shoreSide (publicBlockFaceHost input ((publicBlockFaceMap input).pairing
      (publicBlockEdgeDart input edge side))) = !(shoreSide (publicBlockFaceHost input
        (publicBlockEdgeDart input edge side)))
    rw [publicBlockEdgeDart_pairing, publicBlockEdgeDart_host, publicBlockEdgeDart_host]
    cases side <;> rfl
  have advance (d : Fin map.dartCount) : shore (map.faceRotation d) = !(shore d) := by
    have ends := publicBlockFaceHosts_endpoints input d
    dsimp only at ends
    change shoreSide (publicBlockFaceHost input (map.faceRotation d)) = !(shoreSide (publicBlockFaceHost input d))
    split at ends <;> rcases Prod.mk.inj ends with ⟨first, second⟩ <;> rw [first, second] <;> rfl
  apply map.checkerboardColouringOfBits well shore (computedCheckerboardBit map) _ across sound.1 sound.2
  intro d
  have turning : map.faceRotation (map.pairing d) = map.rotation d :=
    congrArg map.rotation (well.2.1 d)
  rw [← turning, advance, across, Bool.not_not]

variable {l r : ℕ} {P : Presentation l r}

abbrev N_fieldedCheckerboardMove := natBitEncoding
abbrev FieldedCheckerboardMove.Ordinary := SymPlGH.GHStatement.publicInputBits.toFinEncoding
open FieldedCheckerboardMove
private abbrev Choice := optionBitEncoding numericCheckerboardMoveAddressBits

/-- Read the two original incidence rows and the printed root. -/
def seededCheckerboardMapProgram :
    Program (SeededCheckerboardInput P) (NumericCheckerboardMap × ℕ)
      (seededCheckerboardInputBits P) numericCheckerboardMoveInputBits :=
  let fielded := projectFirst (fieldedInputBits P) N_fieldedCheckerboardMove
  let ordinary := Program.ofPolytime publicInputBits Ordinary PlaneInput.toOrdinaryInput
    PlaneInput.toOrdinaryBitized_polytime
  let tables := publicExteriorMapTablesProgram.comp
    (ordinary.comp ((fieldedGraphProgram P).comp fielded))
  (tables.fanout (projectSecond (fieldedInputBits P) N_fieldedCheckerboardMove)).restrictInput

/-- The map program computes the checkerboard map of a seeded input. -/
theorem seededCheckerboardMapProgram_exact (input : SeededCheckerboardInput P) :
    seededCheckerboardMapProgram.run input =
      (numericCheckerboardTables (publicBlockFaceMap input.source.graph), input.seed.val.val) := by
  change (publicExteriorMapTablesProgram.run input.source.graph.toOrdinaryInput, input.val.2) = _
  rw [publicExteriorMapTablesProgram_exact, input.seed_address]

end SymPlGH.Record
