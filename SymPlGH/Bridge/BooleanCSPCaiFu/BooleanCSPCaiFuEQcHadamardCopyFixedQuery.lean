module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEQcHadamardCopyActualTransport
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardScalarProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedParityBasisQuery
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Paid fixed-bound transformed-copy to parity query

The transformed copy and unit parity palettes have identical
indexed arities. Reading the same certified plane code under parity
is therefore an identity-byte standard-TM2 program. A second paid
program counts the source's physical left rows and multiplies the
oracle answer by the exact factor `2^left.length`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- The presentation with the transformed copy signatures up to the bound and the right signatures. -/
noncomputable abbrev caiFuFixedTransformedCopyPresentation
    (P : Presentation 2) (right : List (Statement.Signature P.K 2))
    (bound : ℕ) : Presentation 2 :=
  { K := P.K
    field := P.field
    algebra := P.algebra
    dimension := P.dimension
    coordinates := P.coordinates
    intoQbar := P.intoQbar
    palette := Holographic.palette (caiFuHadamardMatrix (F := P.K))
      (caiFuBoundedCopyPalette right bound) }

/-- The presentation with the parity signatures up to the bound and the right signatures. -/
noncomputable abbrev caiFuFixedParityPresentation
    (P : Presentation 2) (right : List (Statement.Signature P.K 2))
    (bound : ℕ) : Presentation 2 :=
  { K := P.K
    field := P.field
    algebra := P.algebra
    dimension := P.dimension
    coordinates := P.coordinates
    intoQbar := P.intoQbar
    palette := caiFuBoundedEQcPalette
      (right.map (Holographic.rightSignature
        (caiFuHadamardMatrix (F := P.K)))) bound }

/-- Reinterpret the complete planar code under the parity palette.
The printer preserves every raw byte and ordered port. -/
noncomputable def caiFuHCopyFixedToParityProgram
    (P : Presentation 2) (right : List (Statement.Signature P.K 2))
    (bound : ℕ) :
    Program (PlaneInput (caiFuFixedTransformedCopyPresentation P right bound))
      (PlaneInput (caiFuFixedParityPresentation P right bound))
      (planeInputBitEncoding (caiFuFixedTransformedCopyPresentation P right bound))
      (planeInputBitEncoding (caiFuFixedParityPresentation P right bound)) := by
  let source := caiFuFixedTransformedCopyPresentation P right bound
  let target := caiFuFixedParityPresentation P right bound
  let cast : PlaneInput source → PlaneInput target :=
    planeInputEquivOfSameArityProfile source target
      (caiFuEQc_hadamardCopy_sameArityProfile right bound |> samePaletteArityProfile_symm)
  let identity := Program.identity (planeInputBitEncoding source)
  exact {
    run := cast
    outputSize := PolynomialOutputSize.transport_encoding
      (rawFunction := identity.run) (inputMap := id)
      (function := cast)
      (fun _ => rfl) (fun _ => rfl) identity.outputSize
    polytime := PolytimeComputable.transport_encoding
      (rawFunction := identity.run) (inputMap := id)
      (function := cast)
      (fun _ => rfl) (fun _ => rfl) identity.polytime }

/-- The program from the Hadamard copy problem to the parity problem keeps the underlying instance. -/
@[simp] theorem caiFuHCopyFixedToParityProgram_run_val
    (P : Presentation 2) (right : List (Statement.Signature P.K 2))
    (bound : ℕ)
    (input : PlaneInput (caiFuFixedTransformedCopyPresentation P right bound)) :
    ((caiFuHCopyFixedToParityProgram P right bound).run input).val =
      input.val := rfl

/-- The planar Holant value for the transformed copy presentation is `2` to the number of left rows
    times the value for the parity presentation. -/
theorem caiFuHCopyFixedToParityProgram_value
    (P : Presentation 2) (right : List (Statement.Signature P.K 2))
    (bound : ℕ)
    (input : PlaneInput (caiFuFixedTransformedCopyPresentation P right bound)) :
    planarHolantTarget (caiFuFixedTransformedCopyPresentation P right bound)
        input =
      (2 : P.K) ^ input.val.left.length *
        planarHolantTarget (caiFuFixedParityPresentation P right bound)
          ((caiFuHCopyFixedToParityProgram P right bound).run input) := by
  change holant
      (Holographic.palette (caiFuHadamardMatrix (F := P.K))
        (caiFuBoundedCopyPalette right bound)) input.val =
    (2 : P.K) ^ input.val.left.length *
      holant (caiFuBoundedEQcPalette
        (right.map (Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K)))) bound) input.val
  exact caiFuHadamard_boundedCopy_holant_sameCode right bound input.val
    input.property.1

/-- Pay for the left-row scalar using the original fixed-field power
and multiplication machines. -/
noncomputable def caiFuHCopyFixedParityRecoverProgram
    (P : Presentation 2) (right : List (Statement.Signature P.K 2))
    (bound : ℕ) :
    Program
      (PlaneInput (caiFuFixedTransformedCopyPresentation P right bound) × P.K)
      P.K
      (prodBitEncoding
        (planeInputBitEncoding (caiFuFixedTransformedCopyPresentation P right bound))
        (valueBitEncoding P))
      (valueBitEncoding P) := by
  let source := caiFuFixedTransformedCopyPresentation P right bound
  let first := projectFirst (planeInputBitEncoding source) (valueBitEncoding P)
  let answer := projectSecond (planeInputBitEncoding source) (valueBitEncoding P)
  let code := (erasePlaneInputProgram source).comp first
  let scale := (caiFuRawTwoPowerProgram P).comp code
  exact (bitizedFieldMultiplicationProgram P).comp
    (scale.fanout answer)

/-- The recovery program multiplies the answer by `2` to the number of left rows. -/
@[simp] theorem caiFuHCopyFixedParityRecoverProgram_run
    (P : Presentation 2) (right : List (Statement.Signature P.K 2))
    (bound : ℕ)
    (input : PlaneInput (caiFuFixedTransformedCopyPresentation P right bound))
    (answer : P.K) :
    (caiFuHCopyFixedParityRecoverProgram P right bound).run
        (input, answer) =
      (2 : P.K) ^ input.val.left.length * answer := by
  simp [caiFuHCopyFixedParityRecoverProgram,
    caiFuRawTwoPowerProgram_run, erasePlaneInputProgram]

/-- A one-query paid identity-byte conversion for any fixed right
roster. It also applies after appending a named right row. -/
noncomputable def caiFuHCopyFixedToParityFiniteQuery
    (P : Presentation 2) (right : List (Statement.Signature P.K 2))
    (bound : ℕ) :
    StructuredFiniteQuery
      (planeInputBitEncoding (caiFuFixedTransformedCopyPresentation P right bound))
      (planeInputBitEncoding (caiFuFixedParityPresentation P right bound))
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget (caiFuFixedTransformedCopyPresentation P right bound))
      (planarHolantTarget (caiFuFixedParityPresentation P right bound)) :=
  ({ transformProgram := caiFuHCopyFixedToParityProgram P right bound
     recoverProgram := caiFuHCopyFixedParityRecoverProgram P right bound
     correct := fun input => by
       rw [caiFuHCopyFixedParityRecoverProgram_run]
       exact (caiFuHCopyFixedToParityProgram_value P right bound input).symm } :
    ProgramRecovery
      (planeInputBitEncoding (caiFuFixedTransformedCopyPresentation P right bound))
      (planeInputBitEncoding (caiFuFixedParityPresentation P right bound))
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget (caiFuFixedTransformedCopyPresentation P right bound))
      (planarHolantTarget (caiFuFixedParityPresentation P right bound))).toStructuredFiniteQuery 0

/-- Reinterpret a fixed parity plane input in the transformed-copy
palette. The right roster and all physical ports remain identical. -/
noncomputable def caiFuParityFixedToHCopyProgram
    (P : Presentation 2) (right : List (Statement.Signature P.K 2))
    (bound : ℕ) :
    Program (PlaneInput (caiFuFixedParityPresentation P right bound))
      (PlaneInput (caiFuFixedTransformedCopyPresentation P right bound))
      (planeInputBitEncoding (caiFuFixedParityPresentation P right bound))
      (planeInputBitEncoding (caiFuFixedTransformedCopyPresentation P right bound)) := by
  let source := caiFuFixedParityPresentation P right bound
  let target := caiFuFixedTransformedCopyPresentation P right bound
  let cast : PlaneInput source → PlaneInput target :=
    planeInputEquivOfSameArityProfile source target
      (caiFuEQc_hadamardCopy_sameArityProfile right bound)
  let identity := Program.identity (planeInputBitEncoding source)
  exact {
    run := cast
    outputSize := PolynomialOutputSize.transport_encoding
      (rawFunction := identity.run) (inputMap := id)
      (function := cast)
      (fun _ => rfl) (fun _ => rfl) identity.outputSize
    polytime := PolytimeComputable.transport_encoding
      (rawFunction := identity.run) (inputMap := id)
      (function := cast)
      (fun _ => rfl) (fun _ => rfl) identity.polytime }

/-- The program from the parity problem to the Hadamard copy problem keeps the underlying instance. -/
@[simp] theorem caiFuParityFixedToHCopyProgram_run_val
    (P : Presentation 2) (right : List (Statement.Signature P.K 2))
    (bound : ℕ)
    (input : PlaneInput (caiFuFixedParityPresentation P right bound)) :
    ((caiFuParityFixedToHCopyProgram P right bound).run input).val =
      input.val := rfl

/-- The reverse exact value law divides by the paid left-row factor.
Its denominator is nonzero in every exact characteristic-zero field. -/
theorem caiFuParityFixedToHCopyProgram_value
    (P : Presentation 2) (right : List (Statement.Signature P.K 2))
    (bound : ℕ)
    (input : PlaneInput (caiFuFixedParityPresentation P right bound)) :
    planarHolantTarget (caiFuFixedParityPresentation P right bound)
        input =
      ((2 : P.K) ^ input.val.left.length)⁻¹ *
        planarHolantTarget (caiFuFixedTransformedCopyPresentation P right bound)
          ((caiFuParityFixedToHCopyProgram P right bound).run input) := by
  let output := (caiFuParityFixedToHCopyProgram P right bound).run input
  have hforward := caiFuHCopyFixedToParityProgram_value
    P right bound output
  have hnorm :
      holant (Holographic.palette (caiFuHadamardMatrix (F := P.K))
        (caiFuBoundedCopyPalette right bound)) input.val =
      (2 : P.K) ^ input.val.left.length *
        holant (caiFuBoundedEQcPalette
          (right.map (Holographic.rightSignature
            (caiFuHadamardMatrix (F := P.K)))) bound) input.val := by
    simpa only [output, planarHolantTarget,
      caiFuHCopyFixedToParityProgram_run_val,
      caiFuParityFixedToHCopyProgram_run_val] using hforward
  letI : CharZero P.K := algebraRat.charZero P.K
  have hnonzero : (2 : P.K) ^ input.val.left.length ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  change holant (caiFuBoundedEQcPalette
      (right.map (Holographic.rightSignature
        (caiFuHadamardMatrix (F := P.K)))) bound) input.val =
    ((2 : P.K) ^ input.val.left.length)⁻¹ *
      holant (Holographic.palette (caiFuHadamardMatrix (F := P.K))
        (caiFuBoundedCopyPalette right bound)) input.val
  rw [hnorm]
  field_simp

/-- The raw-code parity recovery pays for the
inverse scalar after erasing only the source certificate wrapper. -/
noncomputable def caiFuParityFixedHCopyRecoverProgram
    (P : Presentation 2) (right : List (Statement.Signature P.K 2))
    (bound : ℕ) :
    Program
      (PlaneInput (caiFuFixedParityPresentation P right bound) × P.K)
      P.K
      (prodBitEncoding
        (planeInputBitEncoding (caiFuFixedParityPresentation P right bound))
        (valueBitEncoding P))
      (valueBitEncoding P) :=
  (caiFuRawParityRecoveryProgram P).comp
    ((erasePlaneInputProgram (caiFuFixedParityPresentation P right bound)).parallel
      (Program.identity (valueBitEncoding P)))

/-- The recovery program divides the answer by `2` to the number of left rows. -/
@[simp] theorem caiFuParityFixedHCopyRecoverProgram_run
    (P : Presentation 2) (right : List (Statement.Signature P.K 2))
    (bound : ℕ)
    (input : PlaneInput (caiFuFixedParityPresentation P right bound))
    (answer : P.K) :
    (caiFuParityFixedHCopyRecoverProgram P right bound).run
        (input, answer) =
      ((2 : P.K) ^ input.val.left.length)⁻¹ * answer := by
  simp [caiFuParityFixedHCopyRecoverProgram,
    erasePlaneInputProgram]

/-- The inverse one-query normalizer, for any fixed ordered right
list and without a global graph-size bound. -/
noncomputable def caiFuParityFixedToHCopyFiniteQuery
    (P : Presentation 2) (right : List (Statement.Signature P.K 2))
    (bound : ℕ) :
    StructuredFiniteQuery
      (planeInputBitEncoding (caiFuFixedParityPresentation P right bound))
      (planeInputBitEncoding (caiFuFixedTransformedCopyPresentation P right bound))
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget (caiFuFixedParityPresentation P right bound))
      (planarHolantTarget (caiFuFixedTransformedCopyPresentation P right bound)) :=
  ({ transformProgram := caiFuParityFixedToHCopyProgram P right bound
     recoverProgram := caiFuParityFixedHCopyRecoverProgram P right bound
     correct := fun input => by
       rw [caiFuParityFixedHCopyRecoverProgram_run]
       exact (caiFuParityFixedToHCopyProgram_value P right bound input).symm } :
    ProgramRecovery
      (planeInputBitEncoding (caiFuFixedParityPresentation P right bound))
      (planeInputBitEncoding (caiFuFixedTransformedCopyPresentation P right bound))
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget (caiFuFixedParityPresentation P right bound))
      (planarHolantTarget (caiFuFixedTransformedCopyPresentation P right bound))).toStructuredFiniteQuery 0

end SymPlGH.Bridge
