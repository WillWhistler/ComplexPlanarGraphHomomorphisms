module

public import SymPlGH.Problem.Planar.PlanarPottsTwoCornerFieldsProgram

/-!
# Exact public-word printer for one planar two-corner edge

The physical field writer is followed by the serializer for
the official Potts alphabet. For certified distinct corners on one face,
the output bytes are exactly the public word of the enlarged plane map.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Complete standard TM2 from two framed sites and old tables to the
exact statement-alphabet word of the updated plane map. -/
noncomputable def twoCornerWord :=
  publicFieldsWord.comp twoCornerFields

/-- The two-corner word program prints the numeric fields of the inserted edge. -/
@[simp]
theorem twoCornerWord_run (first second : ℕ)
    (tables : List ℕ × List ℕ) :
    twoCornerWord.run ((first, second), tables) =
      encodePair encodeNat (encodeList encodeNat)
        (twoCornerNumericFields first second tables) := by
  rcases tables with ⟨rotation, pairing⟩
  rfl

end SymPlGH.Problem.Potts
