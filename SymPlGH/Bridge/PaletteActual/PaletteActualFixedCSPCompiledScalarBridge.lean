module

public import SymPlGH.Bridge.PaletteActual.PaletteActualIdentificationSourceScalarProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPResources
public import SymPlGH.Bridge.DiagonalIdentificationFiniteSurjection
public import SymPlGH.Bridge.PaletteActual.PaletteActualIdentificationSchedule
public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableInverseWriter
public import SymPlGH.Bridge.PaletteActual.PaletteActualIdentificationScalar
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicConstraintCompiledDiagonal

/-!
# Printed scalar for the same compiled repeated-scope physical route

The public numeric fold may choose a different valid identification
schedule from an arbitrary semantic schedule. The exact reciprocal
crossing scalar depends on the *printed* adjacent routes. This bridge
uses `publicCompiledIdentificationSchedule`, whose terminal and step
tables are exactly those printed by the source-paid fold, and proves
that the source-paid exact-field scalar program matches that physical
schedule. No equality between different route choices is assumed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- A public constraint word alone prints the exact scalar of its
compiled physical identification schedule in the fixed presentation. -/
noncomputable def publicConstraintIdentificationScalarProgram
    {d : ℕ} (P : Presentation d)
    (routeUnit curlUnit : P.Kˣ) :
    Program RawConstraint P.K RawConstraint.bitEncoding
      P.bitEncoding :=
  (numericIdentificationSourceScalarProgram P
    routeUnit curlUnit).comp
      RawConstraint.firstScopePacketProgram

/-- The route-word counter sees exactly the printed typed schedule,
not a separately selected canonical collision schedule. -/
theorem publicCompiledIdentificationSchedule_routeLength
    {F : Type} [Field F] {d : ℕ}
    (item : RawConstraint) :
    numericIdentificationSourcePaidRouteLengthProgram.run
        item.firstScopePacket =
      (publicCompiledIdentificationSchedule (F := F) (d := d)
        item).routeWordLength := by
  let schedule := publicCompiledIdentificationSchedule
    (F := F) (d := d) item
  rw [numericIdentificationSourcePaidRouteLengthProgram_run]
  have hprint := publicCompiledIdentificationSchedule_printed
    (F := F) (d := d) item
  rw [publicConstraintIdentificationScheduleProgram_run] at hprint
  rw [hprint]
  exact numericIdentificationRouteLengthProgram_schedule schedule

/-- The exact-field scalar program agrees with the compiled physical
route's full unit product, including the terminal relabelling. -/
theorem publicConstraintIdentificationScalarProgram_run
    {d : ℕ} (P : Presentation d)
    (routeUnit curlUnit : P.Kˣ)
    (item : RawConstraint) :
    (publicConstraintIdentificationScalarProgram P
      routeUnit curlUnit).run item =
      ((publicCompiledIdentificationSchedule
        (F := P.K) (d := d) item).fixedScalar
          routeUnit curlUnit : P.K) := by
  let schedule := publicCompiledIdentificationSchedule
    (F := P.K) (d := d) item
  simp only [publicConstraintIdentificationScalarProgram,
    Program.comp_run, RawConstraint.firstScopePacketProgram_run]
  rw [numericIdentificationSourceScalarProgram_run,
    publicCompiledIdentificationSchedule_routeLength
      (F := P.K) (d := d) item]
  have hcount := schedule.identificationCount_eq
  have hident : item.scope.length - item.firstScope.length =
      schedule.identificationCount := by omega
  simp only [RawConstraint.firstScopePacket, List.length_ofFn,
    hident]
  rw [schedule.fixedScalar_eq_powers]
  simp
  rfl

end SymPlGH.Bridge
