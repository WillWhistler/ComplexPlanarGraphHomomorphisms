module

public import SymPlGH.Problem.Planar.PlanarPottsTwoCornerFieldsProgram
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Physical two-corner writer retaining separate numeric rows

The public fields writer already computes the new dart count and the
concatenated rotation and pairing rows. Splitting that framed list at
the new count yields the two rows needed by a subsequent gadget step.
This composition remains a standard TM2 polynomial-time program.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev PlanarPottsTwoCornerTablesProgram.N := natBitEncoding
open PlanarPottsTwoCornerTablesProgram
abbrev PlanarPottsTwoCornerTablesProgram.NL := listBitEncoding N
abbrev PlanarPottsTwoCornerTablesProgram.Rows := prodBitEncoding NL NL
abbrev PlanarPottsTwoCornerTablesProgram.Sites := prodBitEncoding N N
abbrev PlanarPottsTwoCornerTablesProgram.Input := prodBitEncoding Sites Rows

/-- Framed standard TM2 for the two separate enlarged map tables. -/
noncomputable def twoCornerTables :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ × List ℕ)
      Input Rows :=
  (splitAtFramedList N).comp twoCornerFields

/-- The program computes the two-corner numeric tables. -/
@[simp]
theorem twoCornerTables_run (first second : ℕ)
    (tables : List ℕ × List ℕ) :
    twoCornerTables.run ((first, second), tables) =
      twoCornerNumericTables first second tables := by
  rcases tables with ⟨rotation, pairing⟩
  change (splitAtFramedList N).run
      (twoCornerFields.run ((first, second), (rotation, pairing))) = _
  rw [twoCornerFields_run, splitAtFramedList_run]
  simp [twoCornerNumericFields, List.take_append,
    List.drop_append, twoCornerNumericTables]

end SymPlGH.Problem.Potts
