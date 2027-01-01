module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedBooleanOneSolver
public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Costed sparse Boolean column parity

For one variable index, each printed sparse term contributes its
coefficient when the index matches and zero otherwise. The TM2
program sums those contributions and takes parity. Repeated terms
are counted with their original multiplicity.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSizedBooleanColumn.N := natBitEncoding
open FiniteNetworkCyclicSizedBooleanColumn
abbrev FiniteNetworkCyclicSizedBooleanColumn.Pair := prodBitEncoding N N
abbrev FiniteNetworkCyclicSizedBooleanColumn.Terms := listBitEncoding Pair

/-- Numeric contribution of one sparse term to a selected column. -/
def sparseColumnContribution
    (index : ℕ) (term : ℕ × ℕ) : ℕ :=
  if term.1 = index then term.2 else 0

/-- Source-paid indexed contribution test for one term. -/
noncomputable def sparseColumnContributionProgram :
    Program (ℕ × (ℕ × ℕ)) ℕ
      (prodBitEncoding N Pair) N := by
  let In := prodBitEncoding N Pair
  let index : Program _ ℕ In N :=
    projectFirst N Pair
  let term : Program _ (ℕ × ℕ) In Pair :=
    projectSecond N Pair
  let termIndex : Program _ ℕ In N :=
    (projectFirst N N).comp term
  let coefficient : Program _ ℕ In N :=
    (projectSecond N N).comp term
  let sameIndex : Program _ Bool In boolBitEncoding :=
    equal.comp (termIndex.fanout index)
  let zero : Program _ ℕ In N :=
    constant In N 0
  exact (selectByBool N).comp
    (sameIndex.fanout (coefficient.fanout zero))

/-- The contribution program computes the contribution of a term to a column. -/
@[simp] theorem sparseColumnContributionProgram_run
    (index : ℕ) (term : ℕ × ℕ) :
    sparseColumnContributionProgram.run (index, term) =
      sparseColumnContribution index term := by
  simp [sparseColumnContributionProgram,
    sparseColumnContribution]

/-- Sum the contributions at one column modulo two. -/
def sparseColumnBit (index : ℕ)
    (terms : List (ℕ × ℕ)) : Bool :=
  decide (((terms.map
    (sparseColumnContribution index)).sum % 2) = 1)

/-- Source-paid parity of one sparse Boolean column. -/
noncomputable def sparseColumnBitProgram :
    Program (ℕ × List (ℕ × ℕ)) Bool
      (prodBitEncoding N Terms) boolBitEncoding := by
  let In := prodBitEncoding N Terms
  let index : Program _ ℕ In N :=
    projectFirst N Terms
  let terms : Program _ (List (ℕ × ℕ)) In Terms :=
    projectSecond N Terms
  let contributions : Program _ (List ℕ) In
      (listBitEncoding N) :=
    (retainedWordRow sparseColumnContributionProgram).comp
      (index.fanout terms)
  let sum : Program _ ℕ In N :=
    naturalListSum.comp contributions
  let two : Program _ ℕ In N :=
    constant In N 2
  let remainder : Program _ ℕ In N :=
    (projectSecond N N).comp
      (naturalDivMod.comp (sum.fanout two))
  let one : Program _ ℕ In N :=
    constant In N 1
  exact equal.comp (remainder.fanout one)

/-- The column bit program computes the parity bit of a column. -/
@[simp] theorem sparseColumnBitProgram_run
    (index : ℕ) (terms : List (ℕ × ℕ)) :
    sparseColumnBitProgram.run (index, terms) =
      sparseColumnBit index terms := by
  simp [sparseColumnBitProgram, sparseColumnBit,
    sparseColumnContributionProgram_run]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
