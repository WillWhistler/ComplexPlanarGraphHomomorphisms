module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRawHolant
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyIncidencePrinter
public import SymPlGH.Bridge.Gadget.GadgetCanonicalCirclePower

/-!
# Source-paid Hadamard parity scalar correction

The unnormalized Hadamard transform multiplies every left copy row
by two. The complete raw code physically lists all left rows, so a
standard two-tape program builds one unit marker per row, computes
the exact field power, inverts it, and corrects an exact copy-network
oracle answer. This module does not assume a fixed-target compiler
for the arbitrary-arity copy network.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Bridge.ClosedPortTableUniform

/-- One physical unit marker per left row of the complete raw code. -/
noncomputable def caiFuRawLeftMarkersProgram :
    Program RawCode (List Unit) rawCodeBitEncoding
      (listBitEncoding unitBitEncoding) :=
  (mapFramedList
    (constant flatRowEncoding unitBitEncoding ())).comp
      rawCodeLeftFlatRowsProgram

/-- The left markers program lists one marker per left row. -/
@[simp] theorem caiFuRawLeftMarkersProgram_run_length
    (code : RawCode) :
    (caiFuRawLeftMarkersProgram.run code).length =
      code.left.length := by
  simp [caiFuRawLeftMarkersProgram,
    rawCodeLeftFlatRowsProgram_run]

/-- The fixed-field power program computes `2^leftRowCount` from the
source's actual framed left rows. -/
noncomputable def caiFuRawTwoPowerProgram
    (P : Presentation 2) :
    Program RawCode P.K rawCodeBitEncoding
      (valueBitEncoding P) :=
  (domainCirclePowerProgram P).comp caiFuRawLeftMarkersProgram

/-- The two-power program computes the power of two attached to a raw code. -/
@[simp] theorem caiFuRawTwoPowerProgram_run
    (P : Presentation 2) (code : RawCode) :
    (caiFuRawTwoPowerProgram P).run code =
      (2 : P.K) ^ code.left.length := by
  simp [caiFuRawTwoPowerProgram]

/-- For a pair of the source word and one exact copy-network answer,
compute `2^(-leftRowCount)` times the answer. -/
noncomputable def caiFuRawParityRecoveryProgram
    (P : Presentation 2) :
    Program (RawCode × P.K) P.K
      (prodBitEncoding rawCodeBitEncoding (valueBitEncoding P))
      (valueBitEncoding P) := by
  let code := projectFirst rawCodeBitEncoding (valueBitEncoding P)
  let answer := projectSecond rawCodeBitEncoding (valueBitEncoding P)
  let inverse := (bitizedFieldInverseProgram P).comp
    ((caiFuRawTwoPowerProgram P).comp code)
  exact (bitizedFieldMultiplicationProgram P).comp
    (inverse.fanout answer)

/-- The parity recovery program recovers the parity value from the answer. -/
@[simp] theorem caiFuRawParityRecoveryProgram_run
    (P : Presentation 2) (code : RawCode) (answer : P.K) :
    (caiFuRawParityRecoveryProgram P).run (code, answer) =
      ((2 : P.K) ^ code.left.length)⁻¹ * answer := by
  simp [caiFuRawParityRecoveryProgram]

end SymPlGH.Bridge
