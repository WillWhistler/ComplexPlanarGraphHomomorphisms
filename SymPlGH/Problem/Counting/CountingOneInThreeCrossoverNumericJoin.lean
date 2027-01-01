module

public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumTablesProgram
public import SymPlGH.Problem.Planar.PlanarPottsVertexCornerWordProgram
public import SymPlGH.Problem.Counting.CountingOneInThreeCrossoverJoinFirstSplice

/-!
# Numeric vertex joins for the physical crossover splice

The basic law of the raw two-table updater concerns distinct corners. A
transfer can detach a singleton occurrence whose predecessor is the
occurrence itself, so the numeric correctness law must also cover a
repeated corner. The same source-paid updater works in both cases.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Source
open SymPlGH.Complexity.Structured

abbrev CountingOneInThreeCrossoverNumericJoin.N := natBitEncoding
open CountingOneInThreeCrossoverNumericJoin
abbrev CountingOneInThreeCrossoverNumericJoin.Row := listBitEncoding N
abbrev CountingOneInThreeCrossoverNumericJoin.Rows := prodBitEncoding Row Row
abbrev CountingOneInThreeCrossoverNumericJoin.Sites := prodBitEncoding N (prodBitEncoding N N)
abbrev CountingOneInThreeCrossoverNumericJoin.Input := prodBitEncoding Sites Rows

/-- The physical source-paid table swap matches a vertex-corner
join even when both selected darts coincide. -/
theorem joinVertexNumericTables_raw_any
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount) :
    joinVertexNumericTables first.val second.val
        (rawPottsTables code) =
      rawPottsTables (code.joinVertexCorners first second) := by
  by_cases hdistinct : first ≠ second
  · exact joinVertexNumericTables_raw code hwell first second hdistinct
  · have heq : first = second := Classical.not_not.mp hdistinct
    subst second
    apply Prod.ext
    · simp only [joinVertexNumericTables, rawPottsTables,
        MapCode.joinVertexCorners]
      apply List.ext_getElem
      · simp
      · intro index hleft hright
        simp only [List.getElem_set, List.getElem_ofFn]
        split_ifs with hindex
        · subst index
          simp [List.getElem?_eq_getElem,
            Equiv.swap_self]
        · simp [Equiv.swap_self]
    · rfl

/-- Two numeric swaps implement detachment followed by reattachment,
including a singleton selected vertex. -/
def transferNumericTables (predecessor selected target : ℕ)
    (tables : List ℕ × List ℕ) : List ℕ × List ℕ :=
  joinVertexNumericTables selected target
    (joinVertexNumericTables predecessor selected tables)

noncomputable def CountingOneInThreeCrossoverNumericJoin.predecessorField :
    Program ((ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  (projectFirst N (prodBitEncoding N N)).comp
    (projectFirst Sites Rows)

noncomputable def selectedField :
    Program ((ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  ((projectFirst N N).comp
    (projectSecond N (prodBitEncoding N N))).comp
      (projectFirst Sites Rows)

noncomputable def targetField :
    Program ((ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  ((projectSecond N N).comp
    (projectSecond N (prodBitEncoding N N))).comp
      (projectFirst Sites Rows)

noncomputable def CountingOneInThreeCrossoverNumericJoin.tablesField :
    Program ((ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  projectSecond Sites Rows

noncomputable def detachedTables :
    Program ((ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  joinVertexTables.comp
    ((predecessorField.fanout selectedField).fanout tablesField)

/-- Literal standard-TM2 transfer updater on framed numeric map
tables and three supplied dart numbers. -/
noncomputable def transferTables :
    Program ((ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  joinVertexTables.comp
    ((selectedField.fanout targetField).fanout detachedTables)

/-- `transferTables` computes `transferNumericTables`. -/
@[simp] theorem transferTables_run
    (predecessor selected target : ℕ)
    (tables : List ℕ × List ℕ) :
    transferTables.run
        ((predecessor, (selected, target)), tables) =
      transferNumericTables predecessor selected target tables := by
  rfl

end SymPlGH.Problem.Potts
