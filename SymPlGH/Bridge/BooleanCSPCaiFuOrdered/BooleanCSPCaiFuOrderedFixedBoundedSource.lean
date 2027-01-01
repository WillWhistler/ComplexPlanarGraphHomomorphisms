module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUniformEQcLabelPrinter
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Bridge.Challenge.ChallengeOfficialOutputEncoding

/-!
# One fixed bounded parity presentation

For a fixed edge bound, the uniform raw parity source has a typed
`PlaneInput` interpretation in the single bounded EQc presentation.
The underlying numeric word is exactly the paid arity-label
printer's word. This transfer does not claim a fixed finite palette
for arbitrary unbounded input degrees.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F]

private theorem fixedBoundedParityRowValue_ofGet
    {edgeCount : ℕ}
    (side : List (Statement.Signature F 2))
    (assignment : Fin edgeCount → Fin 2)
    (row : Row edgeCount)
    (hlabel : row.ports.length < side.length)
    (sig : Statement.Signature F 2)
    (hget : side.get ⟨row.ports.length, hlabel⟩ = sig)
    (harity : sig.arity = row.ports.length)
    (htable : ∀ bits : Fin sig.arity → Fin 2,
      sig.table bits =
        if SymPlGH.Core.CaiFu.booleanHammingWeight bits % 2 = 0
        then 1 else 0) :
    rowValue side assignment
      (row.mapLabel (fun _ => row.ports.length)) =
        caiFuEvenParityRowValue assignment row := by
  cases hget
  simp only [List.get_eq_getElem] at harity htable
  simp [rowValue, Row.mapLabel, hlabel, harity,
    htable, caiFuEvenParityRowValue]
  have hweight := caiFuHammingWeight_cast harity
    (fun port : Fin row.ports.length =>
      assignment (row.ports.get port))
  exact congrArg
    (fun weight : ℕ => if weight % 2 = 0 then (1 : F) else 0)
    (by simpa [Function.comp_def] using hweight)

/-- The bounded EQc palette accepts every complete raw source whose
left rows each satisfy the fixed degree bound. -/
theorem caiFuLeftArityRelabel_wellFormed_of_leftDegreeBound
    (right : List (Statement.Signature F 2))
    (code : RawCode) (hvalid : CaiFuEQcRawCodeValid right code)
    (maxArity : ℕ) (bounded : ∀ row ∈ code.left, row.ports.length ≤ maxArity) :
    (caiFuLeftArityRelabel code).WellFormed
      (caiFuBoundedEQcPalette right maxArity) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro row hrow
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
    have hbound := bounded old hold
    have hlabel : old.ports.length < maxArity + 2 := by omega
    refine ⟨?_, ?_⟩
    · simpa [caiFuLeftArityRelabel, caiFuBoundedEQcPalette,
        RawCode.mapRowLabels, Row.mapLabel] using hlabel
    · change old.ports.length =
        ((caiFuBoundedEQcPalette right maxArity).left.get
          ⟨old.ports.length, by
            simp [caiFuBoundedEQcPalette]; omega⟩).arity
      rw [caiFuBoundedEQc_get right maxArity old.ports.length hlabel]
      rfl
  · intro row hrow
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
    simpa [caiFuLeftArityRelabel, caiFuBoundedEQcPalette,
      RawCode.mapRowLabels, Row.mapLabel] using
      hvalid.rightValid old hold
  · intro edge
    change (sidePorts (code.mapRowLabels
      (fun row => row.ports.length)
      (fun row => row.label)).left).count edge = 1
    rw [RawCode.sidePorts_mapRowLabels_left]
    exact hvalid.leftOnce edge
  · intro edge
    change (sidePorts (code.mapRowLabels
      (fun row => row.ports.length)
      (fun row => row.label)).right).count edge = 1
    rw [RawCode.sidePorts_mapRowLabels_right]
    exact hvalid.rightOnce edge

/-- A global edge bound implies the required left degree bound. -/
theorem caiFuLeftArityRelabel_wellFormed_fixedBound
    (right : List (Statement.Signature F 2))
    (code : RawCode) (hvalid : CaiFuEQcRawCodeValid right code)
    (maxArity : ℕ) (hmax : code.edgeCount ≤ maxArity) :
    (caiFuLeftArityRelabel code).WellFormed
      (caiFuBoundedEQcPalette right maxArity) :=
  caiFuLeftArityRelabel_wellFormed_of_leftDegreeBound right code hvalid maxArity
    (fun row mem => ((code.row_degree_le_edgeCount hvalid.leftOnce hvalid.rightOnce).1 row mem).trans hmax)

/-- Every bounded degree-labelled parity row reads the same even
parity table as the uniform raw source. -/
theorem caiFuLeftArityRelabel_rowValue_fixedBound
    (right : List (Statement.Signature F 2))
    (maxArity : ℕ) {edgeCount : ℕ}
    (assignment : Fin edgeCount → Fin 2)
    (row : Row edgeCount) (hdegree : row.ports.length ≤ maxArity) :
    rowValue (caiFuBoundedEQcPalette right maxArity).left
      assignment (row.mapLabel (fun _ => row.ports.length)) =
        caiFuEvenParityRowValue assignment row := by
  have hlabel : row.ports.length <
      (caiFuBoundedEQcPalette right maxArity).left.length := by
    simp [caiFuBoundedEQcPalette]
    omega
  have hget :
      (caiFuBoundedEQcPalette right maxArity).left.get
        ⟨row.ports.length, hlabel⟩ =
          caiFuEvenParitySignature row.ports.length :=
    caiFuBoundedEQc_get right maxArity row.ports.length (by omega)
  exact fixedBoundedParityRowValue_ofGet
    (caiFuBoundedEQcPalette right maxArity).left assignment row
    hlabel (caiFuEvenParitySignature row.ports.length)
    hget rfl (by intro bits; rfl)

/-- The fixed bounded presentation and the uniform source have
literally equal partition values on all inputs under the bound. -/
theorem caiFuEQcRawValue_eq_fixedBoundedHolant_of_leftDegreeBound
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (maxArity : ℕ) (bounded : ∀ row ∈ input.val.left, row.ports.length ≤ maxArity) :
    caiFuEQcRawValue right input =
      holant (caiFuBoundedEQcPalette right maxArity)
        (caiFuLeftArityRelabel input.val) := by
  let code := input.val
  unfold caiFuEQcRawValue holant
  apply Finset.sum_congr rfl
  intro assignment _
  have hleft :
      (code.left.map (fun row =>
        rowValue (caiFuBoundedEQcPalette right maxArity).left
          assignment (row.mapLabel (fun _ => row.ports.length)))).prod =
      (code.left.map (caiFuEvenParityRowValue assignment)).prod := by
    congr 1
    apply List.map_congr_left
    intro row hrow
    exact caiFuLeftArityRelabel_rowValue_fixedBound
      right maxArity assignment row (bounded row hrow)
  have hright :
      (code.right.map (fun row =>
        rowValue (caiFuBoundedEQcPalette right maxArity).right
          assignment (row.mapLabel (fun _ => row.label)))).prod =
      (code.right.map (rowValue right assignment)).prod := by
    simp only [caiFuBoundedEQcPalette]
    congr 1
  simp only [caiFuLeftArityRelabel, RawCode.mapRowLabels,
    List.map_map, Function.comp_def]
  rw [hleft, hright]

/-- The raw value of an equality source is the Holant value over the bounded equality palette. -/
theorem caiFuEQcRawValue_eq_fixedBoundedHolant
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (maxArity : ℕ) (hmax : input.val.edgeCount ≤ maxArity) :
    caiFuEQcRawValue right input =
      holant (caiFuBoundedEQcPalette right maxArity)
        (caiFuLeftArityRelabel input.val) :=
  caiFuEQcRawValue_eq_fixedBoundedHolant_of_leftDegreeBound right input maxArity
    (fun row mem => ((input.val.row_degree_le_edgeCount
      input.property.leftOnce input.property.rightOnce).1 row mem).trans hmax)

/-- Bound the left degrees of a complete EQᶜ input, with arbitrary
numbers of rows and edges. -/
abbrev CaiFuLeftDegreeBoundedEQcRawSource
    (right : List (Statement.Signature F 2)) (maxArity : ℕ) :=
  {input : CaiFuEQcRawSource right // ∀ row ∈ input.val.left, row.ports.length ≤ maxArity}

/-- The bit encoding of `CaiFuLeftDegreeBoundedEQcRawSource right maxArity`. -/
noncomputable def caiFuLeftDegreeBoundedEQcRawSourceBitEncoding
    (right : List (Statement.Signature F 2)) (maxArity : ℕ) :
    BitEncoding (CaiFuLeftDegreeBoundedEQcRawSource right maxArity) :=
  (caiFuEQcRawSourceBitEncoding right).restrict
    (fun input => ∀ row ∈ input.val.left, row.ports.length ≤ maxArity)

/-- The plane input of a left-degree-bounded source. -/
def CaiFuLeftDegreeBoundedEQcRawSource.toPlaneInput
    (P : Presentation 2) (maxArity : ℕ)
    (input : CaiFuLeftDegreeBoundedEQcRawSource P.palette.right maxArity) :
    PlaneInput (caiFuBoundedEQcPresentation P maxArity) :=
  ⟨caiFuLeftArityRelabel input.val.val,
    ⟨caiFuLeftArityRelabel_wellFormed_of_leftDegreeBound
      P.palette.right input.val.val input.val.property maxArity input.property,
      caiFuLeftArityRelabel_isPlane input.val.val input.val.property.plane⟩⟩

/-- The planar Holant value of a left-degree-bounded parity source read as a plane input equals its
    source value. -/
theorem CaiFuLeftDegreeBoundedEQcRawSource.toPlaneInput_value
    (P : Presentation 2) (maxArity : ℕ)
    (input : CaiFuLeftDegreeBoundedEQcRawSource P.palette.right maxArity) :
    planarHolantTarget (caiFuBoundedEQcPresentation P maxArity)
        (input.toPlaneInput P maxArity) =
      caiFuEQcRawValue P.palette.right input.val :=
  (caiFuEQcRawValue_eq_fixedBoundedHolant_of_leftDegreeBound
    P.palette.right input.val maxArity input.property).symm

/-- The polynomial-time program sending `input` to `input.toPlaneInput P maxArity`. -/
noncomputable def caiFuLeftDegreeBoundedEQcRawToPlaneProgram
    (P : Presentation 2) (maxArity : ℕ) :
    Program (CaiFuLeftDegreeBoundedEQcRawSource P.palette.right maxArity)
      (PlaneInput (caiFuBoundedEQcPresentation P maxArity))
      (caiFuLeftDegreeBoundedEQcRawSourceBitEncoding P.palette.right maxArity)
      (planeInputRawBackedBitEncoding (caiFuBoundedEQcPresentation P maxArity)) := by
  let right := P.palette.right
  let Input := caiFuLeftDegreeBoundedEQcRawSourceBitEncoding right maxArity
  let Output := planeInputRawBackedBitEncoding (caiFuBoundedEQcPresentation P maxArity)
  let output (input : CaiFuLeftDegreeBoundedEQcRawSource right maxArity) :=
    input.toPlaneInput P maxArity
  exact Program.ofPolytime Input Output output (by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : CaiFuLeftDegreeBoundedEQcRawSource right maxArity => input.val)
      (function := output) (raw := (caiFuEQcRawSourceLabelPrinter right).polytime)
    · intro input; rfl
    · intro input
      rw [caiFuEQcRawSourceLabelPrinter_run]
      rfl)

/-- The left-degree program converts a raw source to its plane input. -/
@[simp] theorem caiFuLeftDegreeBoundedEQcRawToPlaneProgram_run
    (P : Presentation 2) (maxArity : ℕ)
    (input : CaiFuLeftDegreeBoundedEQcRawSource P.palette.right maxArity) :
    (caiFuLeftDegreeBoundedEQcRawToPlaneProgram P maxArity).run input =
      input.toPlaneInput P maxArity := rfl

/-- The polynomial-time program sending `input` to `input.toPlaneInput P maxArity`. -/
noncomputable def caiFuLeftDegreeBoundedEQcRawToOfficialPlaneProgram
    (P : Presentation 2) (maxArity : ℕ) :
    Program (CaiFuLeftDegreeBoundedEQcRawSource P.palette.right maxArity)
      (PlaneInput (caiFuBoundedEQcPresentation P maxArity))
      (caiFuLeftDegreeBoundedEQcRawSourceBitEncoding P.palette.right maxArity)
      (planeInputBitEncoding (caiFuBoundedEQcPresentation P maxArity)) :=
  (planeInputRawBackedToOfficialProgram
    (caiFuBoundedEQcPresentation P maxArity)).comp
      (caiFuLeftDegreeBoundedEQcRawToPlaneProgram P maxArity)

/-- The left-degree official program converts a raw source to its plane input. -/
@[simp] theorem caiFuLeftDegreeBoundedEQcRawToOfficialPlaneProgram_run
    (P : Presentation 2) (maxArity : ℕ)
    (input : CaiFuLeftDegreeBoundedEQcRawSource P.palette.right maxArity) :
    (caiFuLeftDegreeBoundedEQcRawToOfficialPlaneProgram P maxArity).run input =
      input.toPlaneInput P maxArity := by
  simp [caiFuLeftDegreeBoundedEQcRawToOfficialPlaneProgram, planeInputRawBackedToOfficialProgram]

/-- Raw sources whose arities respect the bound. -/
abbrev CaiFuFixedBoundedEQcRawSource
    (right : List (Statement.Signature F 2)) (maxArity : ℕ) :=
  {input : CaiFuEQcRawSource right // input.val.edgeCount ≤ maxArity}

/-- The bit encoding of `CaiFuFixedBoundedEQcRawSource right maxArity`. -/
noncomputable def caiFuFixedBoundedEQcRawSourceBitEncoding
    (right : List (Statement.Signature F 2)) (maxArity : ℕ) :
    BitEncoding (CaiFuFixedBoundedEQcRawSource right maxArity) :=
  (caiFuEQcRawSourceBitEncoding right).restrict
    (fun input => input.val.edgeCount ≤ maxArity)

/-- Reinterpret one source in the fixed bounded presentation. -/
def CaiFuFixedBoundedEQcRawSource.toPlaneInput
    (P : Presentation 2) (maxArity : ℕ)
    (input : CaiFuFixedBoundedEQcRawSource P.palette.right maxArity) :
    PlaneInput (caiFuBoundedEQcPresentation P maxArity) :=
  ⟨caiFuLeftArityRelabel input.val.val,
    ⟨caiFuLeftArityRelabel_wellFormed_fixedBound
      P.palette.right input.val.val input.val.property maxArity
      input.property,
      caiFuLeftArityRelabel_isPlane input.val.val
        input.val.property.plane⟩⟩

/-- The planar Holant value of a fixed-bound parity source read as a plane input equals its source
    value. -/
theorem CaiFuFixedBoundedEQcRawSource.toPlaneInput_value
    (P : Presentation 2) (maxArity : ℕ)
    (input : CaiFuFixedBoundedEQcRawSource P.palette.right maxArity) :
    planarHolantTarget (caiFuBoundedEQcPresentation P maxArity)
        (input.toPlaneInput P maxArity) =
      caiFuEQcRawValue P.palette.right input.val :=
  (caiFuEQcRawValue_eq_fixedBoundedHolant
    P.palette.right input.val maxArity input.property).symm

/-- The fixed-bound type transfer uses exactly the paid
arity-label printer's raw bytes. -/
noncomputable def caiFuFixedBoundedEQcRawToPlaneProgram
    (P : Presentation 2) (maxArity : ℕ) :
    Program (CaiFuFixedBoundedEQcRawSource P.palette.right maxArity)
      (PlaneInput (caiFuBoundedEQcPresentation P maxArity))
      (caiFuFixedBoundedEQcRawSourceBitEncoding P.palette.right maxArity)
      (planeInputRawBackedBitEncoding
        (caiFuBoundedEQcPresentation P maxArity)) := by
  let right := P.palette.right
  let Input := caiFuFixedBoundedEQcRawSourceBitEncoding right maxArity
  let Output := planeInputRawBackedBitEncoding
    (caiFuBoundedEQcPresentation P maxArity)
  let output (input : CaiFuFixedBoundedEQcRawSource right maxArity) :=
    input.toPlaneInput P maxArity
  have hpoly : PolytimeComputable Input Output output := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : CaiFuFixedBoundedEQcRawSource right maxArity =>
        input.val)
      (function := output)
      (raw := (caiFuEQcRawSourceLabelPrinter right).polytime)
    · intro input; rfl
    · intro input
      rw [caiFuEQcRawSourceLabelPrinter_run]
      rfl
  exact Program.ofPolytime Input Output output hpoly

/-- The fixed-bound program converts a raw source to its plane input. -/
@[simp] theorem caiFuFixedBoundedEQcRawToPlaneProgram_run
    (P : Presentation 2) (maxArity : ℕ)
    (input : CaiFuFixedBoundedEQcRawSource P.palette.right maxArity) :
    (caiFuFixedBoundedEQcRawToPlaneProgram P maxArity).run input =
      input.toPlaneInput P maxArity := rfl

/-- Translate the same fixed-bound target into the official public
plane-input encoding without changing its typed planar certificate. -/
noncomputable def caiFuFixedBoundedEQcRawToOfficialPlaneProgram
    (P : Presentation 2) (maxArity : ℕ) :
    Program (CaiFuFixedBoundedEQcRawSource P.palette.right maxArity)
      (PlaneInput (caiFuBoundedEQcPresentation P maxArity))
      (caiFuFixedBoundedEQcRawSourceBitEncoding P.palette.right maxArity)
      (planeInputBitEncoding
        (caiFuBoundedEQcPresentation P maxArity)) :=
  (planeInputRawBackedToOfficialProgram
    (caiFuBoundedEQcPresentation P maxArity)).comp
      (caiFuFixedBoundedEQcRawToPlaneProgram P maxArity)

/-- The fixed-bound official program converts a raw source to its plane input. -/
@[simp] theorem caiFuFixedBoundedEQcRawToOfficialPlaneProgram_run
    (P : Presentation 2) (maxArity : ℕ)
    (input : CaiFuFixedBoundedEQcRawSource P.palette.right maxArity) :
    (caiFuFixedBoundedEQcRawToOfficialPlaneProgram
      P maxArity).run input = input.toPlaneInput P maxArity := by
  simp [caiFuFixedBoundedEQcRawToOfficialPlaneProgram,
    planeInputRawBackedToOfficialProgram]

end SymPlGH.Bridge
