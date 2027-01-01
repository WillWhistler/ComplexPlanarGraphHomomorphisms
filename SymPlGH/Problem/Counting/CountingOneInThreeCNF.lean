module

public import SymPlGH.Problem.Counting.CountingOneInThreeNorEqv

/-!
# A numbered positive one-in-three counting problem

Every clause has three *occurrences* of numbered positive variables.
Indices may repeat, and satisfaction requires exactly one true
occurrence. The public word contains a unary variable count and all
three indices of every clause. The unary count pays for variables that
do not occur in any clause. This is the source interface for the
parsimonious planar one-in-three and three-colouring gadgets.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement

/-- A positive one-in-three formula on numbered variables. -/
structure PositiveOneInThreeCNF where
  varCount : ℕ
  clauses : List (Fin varCount × Fin varCount × Fin varCount)

namespace PositiveOneInThreeCNF

/-- The public variable at each of a clause's three occurrence slots.
Repeated variables remain repeated but the slots are distinct. -/
def rowVariable (formula : PositiveOneInThreeCNF)
    (row : Fin formula.clauses.length) : Fin 3 → Fin formula.varCount :=
  let clause := formula.clauses.get row
  ![clause.1, clause.2.1, clause.2.2]

/-- Exact Boolean semantics with repeated occurrences counted
separately. -/
def Satisfies (formula : PositiveOneInThreeCNF)
    (bits : Fin formula.varCount → Bool) : Prop :=
  ∀ clause ∈ formula.clauses,
    OneInThree (bits clause.1) (bits clause.2.1) (bits clause.2.2)

instance (formula : PositiveOneInThreeCNF)
    (bits : Fin formula.varCount → Bool) :
    Decidable (formula.Satisfies bits) := by
  unfold Satisfies
  infer_instance

instance (formula : PositiveOneInThreeCNF) :
    Fintype {bits : Fin formula.varCount → Bool // formula.Satisfies bits} :=
  Subtype.fintype (formula.Satisfies)

/-- Number of satisfying assignments to the complete numbered
variable set. -/
def count (formula : PositiveOneInThreeCNF) : ℕ :=
  ∑ bits : Fin formula.varCount → Bool,
    if formula.Satisfies bits then 1 else 0

/-- The count of a positive one-in-three formula is the number of its satisfying assignments. -/
theorem count_eq_card (formula : PositiveOneInThreeCNF) :
    formula.count =
      Fintype.card
        {bits : Fin formula.varCount → Bool // formula.Satisfies bits} := by
  classical
  unfold count
  rw [Fintype.card_subtype, Finset.card_filter]

/-- Three unsigned variable indices, in occurrence order. -/
def encodeClause {n : ℕ}
    (clause : Fin n × Fin n × Fin n) : List Alphabet :=
  encodePair encodeNat (encodePair encodeNat encodeNat)
    (clause.1.val, (clause.2.1.val, clause.2.2.val))

/-- Unary variable count followed by the complete framed clause list. -/
def encode (formula : PositiveOneInThreeCNF) : List Alphabet :=
  encodePair ThreeCNF.encodeUnaryCount (encodeList encodeClause)
    (formula.varCount, formula.clauses)

end PositiveOneInThreeCNF

end SymPlGH.Problem
