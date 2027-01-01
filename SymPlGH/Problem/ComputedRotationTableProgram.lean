module

public import SymPlGH.Problem.ComputedRotationArithmeticMachines
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Local framed-table program for the computed LR map

The source TM2 list writers are recoded into the local framed numeric
list format. Their paired output is the exact numbered rotation and
edge-reversal table for every valid occurrence graph.
-/

@[expose] public section

namespace SymPlGH.Medial

open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

abbrev ComputedRotationTableProgram.localNatRow :=
  SymPlGH.listBitEncoding SymPlGH.natBitEncoding
open ComputedRotationTableProgram

theorem sourceNatRow_to_local
    (function : MixedCode → List ℕ)
    (hsource : FP MixedCode.encoding BitEncoding.nat.list function) :
    SymPlGH.Complexity.PolytimeComputable
      MixedCode.encoding.toFinEncoding localNatRow function := by
  have hlocal := hsource.comp
    (PlanarHom.LocalListRecode.fp_recode BitEncoding.nat)
  change SymPlGH.Complexity.PolytimeComputable
    MixedCode.encoding.toFinEncoding localNatRow function at hlocal
  exact hlocal

/-- A standard two-tape polynomial-time program writes both local
numeric successor rows from the mixed graph code. -/
noncomputable def arithmeticTablesProgram :
    Program MixedCode (List ℕ × List ℕ)
      MixedCode.encoding.toFinEncoding
      (SymPlGH.prodBitEncoding localNatRow localNatRow) := by
  let rotation : Program MixedCode (List ℕ)
      MixedCode.encoding.toFinEncoding localNatRow :=
    Program.ofPolytime _ _
      (fun g => (arithmeticTables g).1)
      (sourceNatRow_to_local _ fp_arithmeticRotationTable)
  let pairing : Program MixedCode (List ℕ)
      MixedCode.encoding.toFinEncoding localNatRow :=
    Program.ofPolytime _ _
      (fun g => (arithmeticTables g).2)
      (sourceNatRow_to_local _ fp_arithmeticPairingTable)
  exact (rotation.fanout pairing).transport arithmeticTables
    (fun _ => rfl)

/-- The program computes `arithmeticTables` of a mixed code. -/
@[simp] theorem arithmeticTablesProgram_run (g : MixedCode) :
    arithmeticTablesProgram.run g = arithmeticTables g := rfl

/-- For a valid graph, the program prints exactly the two successor
tables of its computed numbered map. -/
theorem arithmeticTablesProgram_run_map
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    arithmeticTablesProgram.run g =
      SymPlGH.Problem.Potts.rawPottsTables
        (computedRotationMap g hg) := by
  rw [arithmeticTablesProgram_run,
    arithmeticTables_eq_computedNumericTables,
    computedNumericTables_eq_rawPottsTables g hg]

end SymPlGH.Medial
