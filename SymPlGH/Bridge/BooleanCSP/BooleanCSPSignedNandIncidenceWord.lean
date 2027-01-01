module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandIncidenceRows
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSource

/-!
# A paid complete-incidence word for the signed-NAND source

The checked mixed-source writer first prints the exact numeric CSP.
The indexed-scope printer then gives each variable all of its physical
port IDs, and the base-incidence machine prints the complete
right-major `RawCode` word. Its right rows retain the source's ordered
scopes. The flat variable order used here is not asserted to be a
planar rotation.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxHeartbeats 1000000

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity
open SymPlGH.GHStatement

noncomputable abbrev BooleanCSPSignedNandIncidenceWord.SourceBits :=
  SymPlGH.BitEncoding.restrict
    MixedCode.encoding.toFinEncoding (MixedCode.PlanarValid 1 1)
open BooleanCSPSignedNandIncidenceWord

/-- A rational two-colour presentation with an arbitrary fixed
Holant palette. The incidence source below only needs the exact
field; later fixed-palette reductions may choose their own palette. -/
noncomputable def caiFuSignedNandTwoStatePresentation
    (palette : Palette ℚ 2) : SymPlGH.Statement.Presentation 2 where
  K := ℚ
  field := inferInstance
  algebra := inferInstance
  dimension := 1
  coordinates := (LinearEquiv.piUnique ℚ (fun _ : Fin 1 => ℚ)).symm
  intoQbar := algebraMap ℚ Qbar
  palette := palette

/-- The exact numeric CSP source, including isolated vertices, is
printed by the mixed-source TM2. -/
noncomputable def caiFuSignedNandIncidenceNumericProgram :
    Program CaiFuSignedNandPlanarSource RawInstance
      SourceBits RawInstance.complexityBitEncoding :=
  mixedRawBinaryUnaryProgram.restrictInput
    (predicate := MixedCode.PlanarValid 1 1)

/-- The incidence numeric program computes the binary-unary raw code. -/
@[simp] theorem caiFuSignedNandIncidenceNumericProgram_run
    (input : CaiFuSignedNandPlanarSource) :
    caiFuSignedNandIncidenceNumericProgram.run input =
      mixedToBinaryUnaryRaw input.val := by
  simp [caiFuSignedNandIncidenceNumericProgram]

/-- The source-paid rows are generated from the actual printed numeric
CSP, so the two components cannot disagree about flattened port IDs. -/
noncomputable def caiFuSignedNandIncidenceRowsProgram :
    Program CaiFuSignedNandPlanarSource (List (List ℕ))
      SourceBits (listBitEncoding (listBitEncoding natBitEncoding)) :=
  caiFuSignedNandAllOccurrenceRowsProgram.comp
    caiFuSignedNandIncidenceNumericProgram

/-- The incidence rows program lists the occurrence rows of the binary-unary raw code. -/
@[simp] theorem caiFuSignedNandIncidenceRowsProgram_run
    (input : CaiFuSignedNandPlanarSource) :
    caiFuSignedNandIncidenceRowsProgram.run input =
      caiFuSignedNandAllOccurrenceRowsProgram.run
        (mixedToBinaryUnaryRaw input.val) := by
  simp [caiFuSignedNandIncidenceRowsProgram]

end SymPlGH.Bridge
