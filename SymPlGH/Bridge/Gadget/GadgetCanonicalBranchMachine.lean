module

public import SymPlGH.Bridge.Gadget.GadgetZeroCanonicalReduction
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Costed branch routing for canonical gadget substitution

The positive and zero-foreign-label circuits accept proof-carrying input
subtypes. The public challenge input has neither proof. A physical scanner
supplies the branch bit; fixed fallback inputs keep both eager circuits
well-typed. The fallback is never used as the selected answer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

noncomputable abbrev GadgetCanonicalBranchMachine.inputEncoding :=
  planeInputBitEncoding (P.extend newLeft newRight)
open GadgetCanonicalBranchMachine

/-- Read the branch bit from the canonical raw-backed host. -/
noncomputable def canonicalForeignPresentProgram :
    Program (PlaneInput (P.extend newLeft newRight)) Bool
      (inputEncoding P newLeft newRight) boolBitEncoding :=
  (closedForeignPresentProgram P newLeft newRight).comp
    (canonicalExtendedHostProgram P newLeft newRight)

/-- The foreign presence test checks that the canonical host has a foreign vertex. -/
@[simp]
theorem canonicalForeignPresentProgram_run
    (input : PlaneInput (P.extend newLeft newRight)) :
    (canonicalForeignPresentProgram P newLeft newRight).run input =
      decide (0 < foreignVertexCount P.palette
        (canonicalExtendedHost P newLeft newRight input).code) :=
  rfl

noncomputable def rawChoosePositiveCanonicalProgram
    (anchor : PositiveCanonicalInput P newLeft newRight) :
    Program (PlaneInput (P.extend newLeft newRight))
      (PlaneInput (P.extend newLeft newRight))
      (inputEncoding P newLeft newRight)
      (inputEncoding P newLeft newRight) :=
  (selectByBool (inputEncoding P newLeft newRight)).comp
    ((canonicalForeignPresentProgram P newLeft newRight).fanout
      ((Program.identity (inputEncoding P newLeft newRight)).fanout
        (constant (inputEncoding P newLeft newRight)
          (inputEncoding P newLeft newRight) anchor.val)))

@[simp]
theorem rawChoosePositiveCanonicalProgram_run
    (anchor : PositiveCanonicalInput P newLeft newRight)
    (input : PlaneInput (P.extend newLeft newRight)) :
    (rawChoosePositiveCanonicalProgram P newLeft newRight anchor).run input =
      if 0 < foreignVertexCount P.palette
          (canonicalExtendedHost P newLeft newRight input).code
      then input else anchor.val := by
  simp [rawChoosePositiveCanonicalProgram]

/-- Route an ordinary input into the positive circuit; an inhabited
positive input provides the fallback for the other branch. -/
noncomputable def choosePositiveCanonicalInput
    (anchor : PositiveCanonicalInput P newLeft newRight)
    (input : PlaneInput (P.extend newLeft newRight)) :
    PositiveCanonicalInput P newLeft newRight :=
  ⟨(rawChoosePositiveCanonicalProgram
      P newLeft newRight anchor).run input, by
    by_cases h : 0 < foreignVertexCount P.palette
        (canonicalExtendedHost P newLeft newRight input).code
    · simpa [rawChoosePositiveCanonicalProgram_run, h] using h
    · simpa [rawChoosePositiveCanonicalProgram_run, h] using anchor.property⟩

/-- The positive branch selects the input when the host has foreign vertices. -/
@[simp]
theorem choosePositiveCanonicalInput_val
    (anchor : PositiveCanonicalInput P newLeft newRight)
    (input : PlaneInput (P.extend newLeft newRight)) :
    (choosePositiveCanonicalInput P newLeft newRight anchor input).val =
      if 0 < foreignVertexCount P.palette
          (canonicalExtendedHost P newLeft newRight input).code
      then input else anchor.val :=
  rawChoosePositiveCanonicalProgram_run P newLeft newRight anchor input

/-- The program choosing the positive canonical branch of an input, with a fixed anchor. -/
noncomputable def choosePositiveCanonicalInputProgram
    (anchor : PositiveCanonicalInput P newLeft newRight) :
    Program (PlaneInput (P.extend newLeft newRight))
      (PositiveCanonicalInput P newLeft newRight)
      (inputEncoding P newLeft newRight)
      (positiveCanonicalInputBitEncoding P newLeft newRight) := by
  let function := choosePositiveCanonicalInput P newLeft newRight anchor
  let raw := rawChoosePositiveCanonicalProgram P newLeft newRight anchor
  refine { run := function, outputSize := ?_, polytime := ?_ }
  · exact PolynomialOutputSize.transport_encoding id function
      (fun _ => rfl) (fun _ => rfl) raw.outputSize
  · apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := function) (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      rfl

noncomputable def rawChooseZeroCanonicalProgram :
    Program (PlaneInput (P.extend newLeft newRight))
      (PlaneInput (P.extend newLeft newRight))
      (inputEncoding P newLeft newRight)
      (inputEncoding P newLeft newRight) :=
  (selectByBool (inputEncoding P newLeft newRight)).comp
    ((canonicalForeignPresentProgram P newLeft newRight).fanout
      ((constant (inputEncoding P newLeft newRight)
        (inputEncoding P newLeft newRight)
        (emptyZeroCanonicalInput P newLeft newRight).val).fanout
          (Program.identity (inputEncoding P newLeft newRight))))

@[simp]
theorem rawChooseZeroCanonicalProgram_run
    (input : PlaneInput (P.extend newLeft newRight)) :
    (rawChooseZeroCanonicalProgram P newLeft newRight).run input =
      if 0 < foreignVertexCount P.palette
          (canonicalExtendedHost P newLeft newRight input).code
      then (emptyZeroCanonicalInput P newLeft newRight).val
      else input := by
  simp [rawChooseZeroCanonicalProgram]

/-- Route an ordinary input into the zero circuit. -/
noncomputable def chooseZeroCanonicalInput
    (input : PlaneInput (P.extend newLeft newRight)) :
    ZeroCanonicalInput P newLeft newRight :=
  ⟨(rawChooseZeroCanonicalProgram P newLeft newRight).run input, by
    by_cases h : 0 < foreignVertexCount P.palette
        (canonicalExtendedHost P newLeft newRight input).code
    · simpa [rawChooseZeroCanonicalProgram_run, h] using
        (emptyZeroCanonicalInput P newLeft newRight).property
    · have hz : foreignVertexCount P.palette
          (canonicalExtendedHost P newLeft newRight input).code = 0 := by
        omega
      simpa [rawChooseZeroCanonicalProgram_run, h] using hz⟩

/-- The zero branch selects the input when the host has no foreign vertices. -/
@[simp]
theorem chooseZeroCanonicalInput_val
    (input : PlaneInput (P.extend newLeft newRight)) :
    (chooseZeroCanonicalInput P newLeft newRight input).val =
      if 0 < foreignVertexCount P.palette
          (canonicalExtendedHost P newLeft newRight input).code
      then (emptyZeroCanonicalInput P newLeft newRight).val
      else input :=
  rawChooseZeroCanonicalProgram_run P newLeft newRight input

/-- The program choosing the zero canonical branch of an input. -/
noncomputable def chooseZeroCanonicalInputProgram :
    Program (PlaneInput (P.extend newLeft newRight))
      (ZeroCanonicalInput P newLeft newRight)
      (inputEncoding P newLeft newRight)
      (zeroCanonicalInputBitEncoding P newLeft newRight) := by
  let function := chooseZeroCanonicalInput P newLeft newRight
  let raw := rawChooseZeroCanonicalProgram P newLeft newRight
  refine { run := function, outputSize := ?_, polytime := ?_ }
  · exact PolynomialOutputSize.transport_encoding id function
      (fun _ => rfl) (fun _ => rfl) raw.outputSize
  · apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := function) (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      rfl

/-- If no positive canonical input exists, every ordinary input can be
sent directly to the zero circuit. -/
def zeroCanonicalInputOfNoPositive
    (hnone : ¬ Nonempty (PositiveCanonicalInput P newLeft newRight))
    (input : PlaneInput (P.extend newLeft newRight)) :
    ZeroCanonicalInput P newLeft newRight :=
  ⟨input, by
    have hnot : ¬ 0 < foreignVertexCount P.palette
        (canonicalExtendedHost P newLeft newRight input).code := by
      intro h
      exact hnone ⟨⟨input, h⟩⟩
    omega⟩

/-- The zero canonical branch, when no positive canonical input exists. -/
noncomputable def zeroCanonicalInputOfNoPositiveProgram
    (hnone : ¬ Nonempty (PositiveCanonicalInput P newLeft newRight)) :
    Program (PlaneInput (P.extend newLeft newRight))
      (ZeroCanonicalInput P newLeft newRight)
      (inputEncoding P newLeft newRight)
      (zeroCanonicalInputBitEncoding P newLeft newRight) := by
  let function := zeroCanonicalInputOfNoPositive P newLeft newRight hnone
  let raw := Program.identity (inputEncoding P newLeft newRight)
  refine { run := function, outputSize := ?_, polytime := ?_ }
  · exact PolynomialOutputSize.transport_encoding id function
      (fun _ => rfl) (fun _ => rfl) raw.outputSize
  · apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := function) (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      rfl

end SymPlGH.Bridge
