module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialPortWireReconcile
public import SymPlGH.Bridge.Challenge.ChallengeClosedPortTableUniform
public import SymPlGH.Bridge.Challenge.ChallengeClosedOfficialEncoding
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.OptionMap
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Source-paid wire equations from non-affine physical pins

Each physical `(occurrence, port, label)` pin is resolved through the
official numeric port-flag table to an optional `(edge, label)`
equation. A malformed port produces `none`. Equations remain in their
original order, so duplicate pins and contradictory labels are
represented explicitly in the output word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkOfficialNonAffineWireEquationsProgram := natBitEncoding
abbrev FiniteNetworkOfficialNonAffineWireEquationsProgram.NN := prodBitEncoding N_finiteNetworkOfficialNonAffineWireEquationsProgram N_finiteNetworkOfficialNonAffineWireEquationsProgram
open FiniteNetworkOfficialNonAffineWireEquationsProgram
abbrev FiniteNetworkOfficialNonAffineWireEquationsProgram.Pin := prodBitEncoding N_finiteNetworkOfficialNonAffineWireEquationsProgram NN
abbrev FiniteNetworkOfficialNonAffineWireEquationsProgram.Pins := listBitEncoding Pin
abbrev Eqn := NN
abbrev OptEqn := optionBitEncoding Eqn
abbrev Eqns := listBitEncoding OptEqn
abbrev FiniteNetworkOfficialNonAffineWireEquationsProgram.LN := listBitEncoding N_finiteNetworkOfficialNonAffineWireEquationsProgram
abbrev FiniteNetworkOfficialNonAffineWireEquationsProgram.LLN := listBitEncoding LN
abbrev QL_finiteNetworkOfficialNonAffineWireEquationsProgram := listBitEncoding ratBitEncoding

/-- Pair an optional edge number with its displayed label. An absent
edge remains absent, with no fabricated default equation. -/
noncomputable def optionalWireEquationProgram :
    Program (Option ℕ × ℕ) (Option (ℕ × ℕ))
      (prodBitEncoding (optionBitEncoding N_finiteNetworkOfficialNonAffineWireEquationsProgram) N_finiteNetworkOfficialNonAffineWireEquationsProgram) OptEqn := by
  let In := prodBitEncoding (optionBitEncoding N_finiteNetworkOfficialNonAffineWireEquationsProgram) N_finiteNetworkOfficialNonAffineWireEquationsProgram
  let edge : Program _ (Option ℕ) In (optionBitEncoding N_finiteNetworkOfficialNonAffineWireEquationsProgram) :=
    projectFirst (optionBitEncoding N_finiteNetworkOfficialNonAffineWireEquationsProgram) N_finiteNetworkOfficialNonAffineWireEquationsProgram
  let label : Program _ ℕ In N_finiteNetworkOfficialNonAffineWireEquationsProgram :=
    projectSecond (optionBitEncoding N_finiteNetworkOfficialNonAffineWireEquationsProgram) N_finiteNetworkOfficialNonAffineWireEquationsProgram
  let presentValue : Program _ (ℕ × ℕ) In Eqn :=
    ((optionGetD N_finiteNetworkOfficialNonAffineWireEquationsProgram 0).comp edge).fanout label
  let present : Program _ (Option (ℕ × ℕ)) In OptEqn :=
    (optionSome Eqn).comp presentValue
  let absent : Program _ (Option (ℕ × ℕ)) In OptEqn :=
    constant In OptEqn none
  exact (selectByBool OptEqn).comp
    (((optionIsSome N_finiteNetworkOfficialNonAffineWireEquationsProgram).comp edge).fanout
      (present.fanout absent))

/-- The optional wire equation program pairs a present wire with the label. -/
@[simp] theorem optionalWireEquationProgram_run
    (edge : Option ℕ) (label : ℕ) :
    optionalWireEquationProgram.run (edge, label) =
      edge.map (fun index => (index, label)) := by
  cases edge <;> simp [optionalWireEquationProgram]

/-- Resolve one physical pin using the proof-free closed port table.
The parser reads the occurrence row and port position before dividing
the flag number by two. -/
noncomputable def rawPortPinWireEquationProgram :
    Program (RawCode × (ℕ × (ℕ × ℕ)))
      (Option (ℕ × ℕ))
      (prodBitEncoding rawCodeBitEncoding Pin) OptEqn := by
  let In := prodBitEncoding rawCodeBitEncoding Pin
  let code : Program _ RawCode In rawCodeBitEncoding :=
    projectFirst rawCodeBitEncoding Pin
  let pin : Program _ (ℕ × (ℕ × ℕ)) In Pin :=
    projectSecond rawCodeBitEncoding Pin
  let vertex : Program _ ℕ In N_finiteNetworkOfficialNonAffineWireEquationsProgram :=
    (projectFirst N_finiteNetworkOfficialNonAffineWireEquationsProgram NN).comp pin
  let tail : Program _ (ℕ × ℕ) In NN :=
    (projectSecond N_finiteNetworkOfficialNonAffineWireEquationsProgram NN).comp pin
  let port : Program _ ℕ In N_finiteNetworkOfficialNonAffineWireEquationsProgram :=
    (projectFirst N_finiteNetworkOfficialNonAffineWireEquationsProgram N_finiteNetworkOfficialNonAffineWireEquationsProgram).comp tail
  let label : Program _ ℕ In N_finiteNetworkOfficialNonAffineWireEquationsProgram :=
    (projectSecond N_finiteNetworkOfficialNonAffineWireEquationsProgram N_finiteNetworkOfficialNonAffineWireEquationsProgram).comp tail
  let portTable : Program _ (List (List ℕ)) In LLN :=
    ClosedPortTableUniform.program.comp code
  let portRow : Program _ (List ℕ) In LN :=
    (selectFramedListGetD LN []).comp
      (vertex.fanout portTable)
  let flag : Program _ (Option ℕ) In (optionBitEncoding N_finiteNetworkOfficialNonAffineWireEquationsProgram) :=
    (selectOptionalFramedList N_finiteNetworkOfficialNonAffineWireEquationsProgram).comp
      (port.fanout portRow)
  let edge : Program _ (Option ℕ) In (optionBitEncoding N_finiteNetworkOfficialNonAffineWireEquationsProgram) :=
    (mapOptionProgram divTwo 0).comp flag
  exact optionalWireEquationProgram.comp (edge.fanout label)

/-- The port pin equation program looks up the wire of a pinned port. -/
@[simp] theorem rawPortPinWireEquationProgram_run
    (code : RawCode) (pin : ℕ × (ℕ × ℕ)) :
    rawPortPinWireEquationProgram.run (code, pin) =
      (officialPortWireIndex? code pin.1 pin.2.1).map
        (fun edge => (edge, pin.2.2)) := by
  simp [rawPortPinWireEquationProgram,
    officialPortWireIndex?, Option.map_bind]
  cases (closedRawShape code).portFlag[pin.1]?
  · simp
  · simp only [Option.getD_some, Option.bind_some]
    congr 1

/-- Resolve an entire physical pin list, retaining malformed and
contradictory entries as explicit optional equation rows. -/
noncomputable def rawPortPinsWireEquationsProgram :
    Program (RawCode × List (ℕ × (ℕ × ℕ)))
      (List (Option (ℕ × ℕ)))
      (prodBitEncoding rawCodeBitEncoding Pins) Eqns :=
  retainedWordRow rawPortPinWireEquationProgram

/-- The wire equations program writes the wire equations of the port pins. -/
@[simp] theorem rawPortPinsWireEquationsProgram_run
    (code : RawCode) (pins : List (ℕ × (ℕ × ℕ))) :
    rawPortPinsWireEquationsProgram.run (code, pins) =
      pins.map fun pin =>
        (officialPortWireIndex? code pin.1 pin.2.1).map
          (fun edge => (edge, pin.2.2)) := by
  simp [rawPortPinsWireEquationsProgram]

/-- The official one-cup consumer prints edge equations from only
the filtered non-affine mass-one port pins. -/
noncomputable def finiteNetworkOfficialCupNonAffineWireEquationsProgram
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool) :
    Program (PlaneInput P × List ℚ)
      (List (Option (ℕ × ℕ)))
      (prodBitEncoding (planeInputBitEncoding P) QL_finiteNetworkOfficialNonAffineWireEquationsProgram) Eqns := by
  let In := prodBitEncoding (planeInputBitEncoding P) QL_finiteNetworkOfficialNonAffineWireEquationsProgram
  let plane : Program _ (PlaneInput P) In
      (planeInputBitEncoding P) :=
    projectFirst (planeInputBitEncoding P) QL_finiteNetworkOfficialNonAffineWireEquationsProgram
  let erase : Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding :=
    { run := Subtype.val
      outputSize := ClosedOfficialEncoding.planeInput_rawCode_outputSize P
      polytime := ClosedOfficialEncoding.planeInput_rawCode_polytime P }
  let code : Program _ RawCode In rawCodeBitEncoding :=
    erase.comp plane
  let pins : Program _ (List (ℕ × (ℕ × ℕ))) In Pins :=
    finiteNetworkOfficialCupNonAffinePinsProgram
      P tables leftMask rightMask
  exact rawPortPinsWireEquationsProgram.comp (code.fanout pins)

/-- The official wire equations program writes the non-affine wire equations. -/
@[simp] theorem finiteNetworkOfficialCupNonAffineWireEquationsProgram_run
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (input : PlaneInput P) (witness : List ℚ) :
    (finiteNetworkOfficialCupNonAffineWireEquationsProgram
      P tables leftMask rightMask).run (input, witness) =
      ((finiteNetworkOfficialCupNonAffinePinsProgram
        P tables leftMask rightMask).run (input, witness)).map
          (fun pin =>
            (officialPortWireIndex? input.val pin.1 pin.2.1).map
              (fun edge => (edge, pin.2.2))) := by
  simp [finiteNetworkOfficialCupNonAffineWireEquationsProgram]

end SymPlGH.Bridge
