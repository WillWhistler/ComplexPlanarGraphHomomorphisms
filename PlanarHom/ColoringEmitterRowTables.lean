/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringEmitterRowTables.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringEmitterRowMachines
public import PlanarHom.ColoringWireMacroRows
public import PlanarHom.ColoringCrossMacroRowsRaw
public import PlanarHom.ColoringFanMacroRowsRaw
public import PlanarHom.ColoringTestMacroRows

/-! The runtime consumes the same frozen coordinate-derived local rows as the
geometric proof. These are finite constants, with the original edge order. -/

@[expose] public section

namespace PlanarHom.ColoringEmitterRows
open Complexity PositiveBlockProgram ParsimoniousNorOneInThree

def macroTable : RowTable
  | .wire => List.ofFn ColoringWireMacroRows.raw
  | .cross => List.ofFn ColoringCrossMacroRows.raw
  | .fan => List.ofFn ColoringFanMacroRows.raw
  | .test => List.ofFn ColoringTestMacroRows.raw

def compileRows : NumericFormula→List (List Dart) := rows macroTable

theorem fp_compileRows : FP formulaEncoding rowsCode compileRows := fp_rows macroTable

theorem compileRows_length (f : NumericFormula) : (compileRows f).length=(ColoringEmitter.compile f).vertices := by
  simp [compileRows,rows]

theorem compileRows_empty (n : ℕ) : compileRows (n,[])=[] := by
  simp [compileRows,rows,ColoringEmitter.compile]

end PlanarHom.ColoringEmitterRows
