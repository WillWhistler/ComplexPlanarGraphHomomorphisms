module

public import SymPlGH.Problem.Planar.PlanarPottsMixedPortJoinSequence
public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumNumericTables
public import SymPlGH.Problem.Planar.PlanarPottsVertexCornerWordProgram
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Numeric tables for mixed component and face joins

Every mixed join swaps two rotation successors on the same fixed dart
carrier. Its table operation is uniform whether the topological
certificate joins components or splits a face. This identifies the
numeric fold with each certified geometric stage, including temporarily
disconnected stages that have no official plane-query encoding.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Problem
open SymPlGH.Complexity.Structured

abbrev PlanarPottsMixedPortJoinNumeric.N := natBitEncoding
open PlanarPottsMixedPortJoinNumeric
abbrev PlanarPottsMixedPortJoinNumeric.NL := listBitEncoding N
abbrev PlanarPottsMixedPortJoinNumeric.Rows := prodBitEncoding NL NL
abbrev PlanarPottsMixedPortJoinNumeric.Sites := prodBitEncoding N N

/-- A source-paid numeric join step on a pair of named corner darts. -/
noncomputable def mixedPortNumericStepProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ))
      (List ℕ × List ℕ) (prodBitEncoding Rows Sites) Rows :=
  joinVertexTables.comp (swapProduct Rows Sites)

/-- Running `mixedPortNumericStepProgram` on `(tables, (first, second))` returns
    `joinVertexNumericTables first second tables`. -/
@[simp] theorem mixedPortNumericStepProgram_run
    (tables : List ℕ × List ℕ) (first second : ℕ) :
    mixedPortNumericStepProgram.run (tables, (first, second)) =
      joinVertexNumericTables first second tables := rfl

end SymPlGH.Problem.Potts
