module

public import SymPlGH.Problem.Counting.CountingOneInThreePublicListParser
public import SymPlGH.Problem.Planar.PlanarPottsSourceTableProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Physical parsing of nested one-in-three clause words

Two public-pair scans isolate the three natural indices of one clause.
Each natural word is converted to canonical binary bits. A wrapped-list
scan and framed map apply this to every clause of the exact public
table word, preserving occurrence order and repeated indices.
-/

@[expose] public section

namespace SymPlGH.Problem.OneInThreePublicClauseParser

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured
open OneInThreePublicEncoding

abbrev CountingOneInThreePublicClauseParser.N := natBitEncoding
open CountingOneInThreePublicClauseParser
abbrev CountingOneInThreePublicClauseParser.Pair := prodBitEncoding N N
abbrev CountingOneInThreePublicClauseParser.Triple := prodBitEncoding N Pair
abbrev CountingOneInThreePublicClauseParser.Rows := listBitEncoding Triple

def naturalPairWord (pair : ℕ × ℕ) : List Alphabet :=
  encodePair encodeNat encodeNat pair

/-- Exact parser of one nested pair of numeric indices. -/
noncomputable def naturalPair :
    Program (ℕ × ℕ) (ℕ × ℕ)
      (bitizedEncoding naturalPairWord naturalPair_injective)
      Pair :=
  (Potts.bitizedNaturalToCanonical.parallel
    Potts.bitizedNaturalToCanonical).comp
    (OneInThreePublicPairParser.pairFields
      encodeNat encodeNat encodeNat_injective
      encodeNat_injective encodeNat_noComma)

/-- The natural pair program returns the pair. -/
@[simp] theorem naturalPair_run (a b : ℕ) :
    naturalPair.run (a, b) = (a, b) := by
  rfl

/-- Exact parser of all three indices in a nested public clause. -/
noncomputable def clause :
    Program (ℕ × ℕ × ℕ) (ℕ × ℕ × ℕ)
      (bitizedEncoding clauseWord clauseWord_injective)
      Triple :=
  (Potts.bitizedNaturalToCanonical.parallel naturalPair).comp
    (OneInThreePublicPairParser.pairFields
      encodeNat naturalPairWord encodeNat_injective
      naturalPair_injective encodeNat_noComma)

/-- The clause parser returns the clause triple. -/
@[simp] theorem clause_run (a b c : ℕ) :
    clause.run (a, b, c) = (a, b, c) := by
  rfl

/-- Exact parser of a complete public clause table into canonical
framed numeric triples. -/
noncomputable def clauses :
    Program (List (ℕ × ℕ × ℕ))
      (List (ℕ × ℕ × ℕ))
      (bitizedEncoding clauseTableWord clauseTableWord_injective)
      Rows :=
  (mapFramedList clause).comp
    (OneInThreePublicListParser.wrappedList
      clauseWord clauseWord_injective
      clauseTableWord_injective clauseWord_wrapped)

/-- The clause parser returns the clause rows. -/
@[simp] theorem clauses_run
    (rows : List (ℕ × ℕ × ℕ)) :
    clauses.run rows = rows := by
  change rows.map clause.run = rows
  have hrun : clause.run = id := by
    funext ⟨a, b, c⟩
    exact clause_run a b c
  simp [hrun]

end SymPlGH.Problem.OneInThreePublicClauseParser
