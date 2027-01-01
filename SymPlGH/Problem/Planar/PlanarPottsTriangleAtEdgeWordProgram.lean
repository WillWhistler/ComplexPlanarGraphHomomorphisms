module

public import SymPlGH.Problem.Planar.PlanarPottsTwoCornerTablesProgram
public import SymPlGH.Problem.Planar.PlanarPottsTwoCornerWordProgram
public import SymPlGH.Problem.Planar.PlanarPottsTriangleAtEdgeColouring

/-!
# Physical triangle-completion writer

The source supplies an oriented dart and a predecessor at the other
endpoint. A framed TM2 first inserts a pendant edge, then joins its
leaf to the predecessor corner. The table variant retains both numeric
rows for composition; the word variant prints the exact official public
Potts encoding. Correctness assumes the supplied predecessor certifies
the intended edge, which also certifies planarity of the output.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev PlanarPottsTriangleAtEdgeWordProgram.N := natBitEncoding
open PlanarPottsTriangleAtEdgeWordProgram
abbrev PlanarPottsTriangleAtEdgeWordProgram.NL := listBitEncoding N
abbrev PlanarPottsTriangleAtEdgeWordProgram.Rows := prodBitEncoding NL NL
abbrev PlanarPottsTriangleAtEdgeWordProgram.Sites := prodBitEncoding N N
abbrev PlanarPottsTriangleAtEdgeWordProgram.Input := prodBitEncoding Sites Rows

noncomputable def PlanarPottsTriangleAtEdgeWordProgram.sitesField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (ℕ × ℕ) Input Sites :=
  projectFirst Sites Rows

noncomputable def PlanarPottsTriangleAtEdgeWordProgram.siteField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  (projectFirst N N).comp sitesField

noncomputable def PlanarPottsTriangleAtEdgeWordProgram.predecessorField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  (projectSecond N N).comp sitesField

noncomputable def PlanarPottsTriangleAtEdgeWordProgram.tablesField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ × List ℕ)
      Input Rows :=
  projectSecond Sites Rows

noncomputable def PlanarPottsTriangleAtEdgeWordProgram.oldCount :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  (lengthFramedList N).comp ((projectFirst NL NL).comp tablesField)

noncomputable def joinedSites :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (ℕ × ℕ)
      Input Sites :=
  (successor.comp oldCount).fanout predecessorField

noncomputable def pendantRows :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ × List ℕ)
      Input Rows :=
  pendantTables.comp (siteField.fanout tablesField)

/-- Standard TM2 retaining separate rows after triangle completion. -/
noncomputable def triangleAtEdgeTables :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ × List ℕ)
      Input Rows :=
  twoCornerTables.comp (joinedSites.fanout pendantRows)

/-- The triangle tables program inserts the closing edge into the pendant tables. -/
@[simp]
theorem triangleAtEdgeTables_run (site predecessor : ℕ)
    (tables : List ℕ × List ℕ) :
    triangleAtEdgeTables.run ((site, predecessor), tables) =
      twoCornerNumericTables (tables.1.length + 1) predecessor
        (pendantNumericTables site tables) := by
  rcases tables with ⟨rotation, pairing⟩
  change twoCornerTables.run
      ((rotation.length + 1, predecessor),
        pendantNumericTables site (rotation, pairing)) = _
  exact twoCornerTables_run _ _ _

/-- Standard TM2 printing the literal public word of the completed
triangle. -/
noncomputable def triangleAtEdgeWord :=
  twoCornerWord.comp (joinedSites.fanout pendantRows)

/-- The triangle word program runs the two-corner word program on the pendant tables of `site`,
    with first length one more than that of the first table. -/
@[simp]
theorem triangleAtEdgeWord_run (site predecessor : ℕ)
    (tables : List ℕ × List ℕ) :
    triangleAtEdgeWord.run ((site, predecessor), tables) =
      twoCornerWord.run
        ((tables.1.length + 1, predecessor),
          pendantNumericTables site tables) := by
  rcases tables with ⟨rotation, pairing⟩
  rfl

end SymPlGH.Problem.Potts
