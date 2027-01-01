module

public import SymPlGH.Bridge.Gadget.GadgetFinalQueryMachine
public import SymPlGH.Bridge.Challenge.ChallengeClosedOfficialEncoding

/-!
# Canonical closed host for an extended-palette challenge query

The official challenge input has a polynomial-time closed-code constructor.
Its canonical shape has zero free circles and its diagram value is exactly
the challenge Holant value. This is the input class on which the
circle-factor recovery has polynomial output size.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

/-- Canonical closed, planar, bipartite code of one extended-palette
challenge instance. -/
def canonicalExtendedHost
    (input : PlaneInput (P.extend newLeft newRight)) :
    ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight) :=
  ⟨closedLabelledPlaneInput (P.extend newLeft newRight) input,
    closedLabelledPlaneInput_palettePlaneCode
      (P.extend newLeft newRight) input,
    rfl⟩

/-- A canonical challenge input has no free-circle counter. -/
@[simp]
theorem canonicalExtendedHost_circles
    (input : PlaneInput (P.extend newLeft newRight)) :
    (canonicalExtendedHost P newLeft newRight
      input).code.shape.circles = 0 :=
  rfl

/-- The closed-constructor TM2 produces the canonical certified
extended-palette host with the same raw-backed code bytes. -/
noncomputable def canonicalExtendedHostProgram :
    Program
      (PlaneInput (P.extend newLeft newRight))
      (ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight))
      (planeInputBitEncoding (P.extend newLeft newRight))
      (closedPalettePlaneCodeBitEncoding
        (P.palette.extend newLeft newRight)) := by
  let extended := P.extend newLeft newRight
  let raw : Program (PlaneInput extended)
      (SymPlGH.Diagram.LabelledCode (fun _ => Bool × ℕ))
      (planeInputBitEncoding extended)
      closedLabelledRawBackedBitEncoding :=
    { run := closedLabelledPlaneInput extended
      outputSize := closedPlaneInput_polynomialOutputSize_rawBacked
        extended
      polytime :=
        ClosedOfficialEncoding.closedLabelledPlaneInput_polytime
          extended }
  let function := canonicalExtendedHost P newLeft newRight
  refine {
    run := function
    outputSize := ?_
    polytime := ?_
  }
  · exact PolynomialOutputSize.transport_encoding
      id function (fun _ => rfl) (fun _ => rfl) raw.outputSize
  · apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := function)
      (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      rfl

/-- The canonical host's diagram value is exactly the official challenge
value, since no free circles were added by the constructor. -/
theorem canonicalExtendedHost_diagramValue
    (input : PlaneInput (P.extend newLeft newRight)) :
    (canonicalExtendedHost P newLeft newRight input).diagramValue =
      planarHolantTarget (P.extend newLeft newRight) input := by
  have h := closedLabelledPlaneInput_evaluate
    (P.extend newLeft newRight) input
  change ((closedLabelledPlaneInput
    (P.extend newLeft newRight) input).denote
      (closedLabelledPlaneInput_wellFormed
        (P.extend newLeft newRight) input)
      (closedPaletteSignature
        (P.palette.extend newLeft newRight))).evaluate Fin.elim0 =
      holant (P.palette.extend newLeft newRight) input.val at h
  unfold canonicalExtendedHost ClosedPalettePlaneCode.diagramValue
    planarHolantTarget
  change ((closedLabelledPlaneInput
    (P.extend newLeft newRight) input).denote
      (closedLabelledPlaneInput_wellFormed
        (P.extend newLeft newRight) input)
      (closedPaletteSignature
        (P.palette.extend newLeft newRight))).evaluate
          (fun boundary : Fin 0 =>
            Fin.elim0 (Fin.cast (by rfl) boundary)) =
      holant (P.palette.extend newLeft newRight) input.val
  have hassign :
      ((fun boundary : Fin 0 =>
        Fin.elim0 (Fin.cast (by rfl) boundary)) : Fin 0 → Fin d) =
          (Fin.elim0 : Fin 0 → Fin d) := by
    funext boundary
    exact Fin.elim0 boundary
  rw [hassign]
  exact h

end SymPlGH.Bridge
