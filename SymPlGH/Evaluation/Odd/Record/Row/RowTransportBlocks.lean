module

public import SymPlGH.Evaluation.Odd.Record.Row.RowWordBlocks

/-!
# The blocks of the transports

Lemma 12.9 (a transport is a node of kind F whose child is the bent strip:
its support at a column is the union over the slots of its old current and the directions of the bent strip of the
fibres of these readings, at the pairs which the read table sends to a line), with the quotient lemma (Lemma 12.4).

When the support of a node at a column is, on the domain, the tuples at which the column is reached, a reading takes a
value `a`, a direction takes a value `b`, and the pair `(a, b)` passes a test at the column, and the fibres of the
reading and of the direction are definitions before the block, the block of unions of the conjunctions of these fibres
at the pairs passing the test at the reached columns denotes the support and the output classes of the node
(`denotesAt_transportBlock`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Summation (FramePiece DenotesAt)

section Transport

attribute [local instance] Classical.propDecidable

variable {N q r₀ : ℕ} (nb nC : ℕ) {dom : (Fin N → Fin q) → Prop} {lab : ℕ → (Fin N → Fin q) → Fin r₀}
  {rel : ℕ → (Fin N → Fin q) → Prop}

/-- **The block of a transport**: at a column, for every value `a` of the reading and every direction `b` passing the
test `ok` at the reached column, the conjunction of the fibre `fA a` of the reading and the fibre `fB col b` of the
direction; at a column and a class the entry `oIdx col K` of the word table of the output. -/
def transportBlock {m nP : ℕ} (reached : Fin nb → Prop) (ok : Fin nb → Fin m → Fin nP → Prop) (fA : Fin m → ℕ)
    (fB : Fin nb → Fin nP → ℕ) (oIdx : Fin nb → Fin nC → ℕ) : SymPlGH.Evaluation.Summation.FoldDefs r₀ :=
  unionBlock nb nC
    (fun col => (pairExtras (List.finRange m) (List.finRange nP) (fun a b => reached col ∧ ok col a b) fA (fB col)).map
      fun ex => (([] : List ℕ), ex))
    (fun col K => [([], [oIdx col K])])

end Transport

end SymPlGH.Evaluation.Odd.Record
