module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocksFacts
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocksFlat
public import SymPlGH.Evaluation.Odd.Record.Entry
public import SymPlGH.Evaluation.Odd.Record.Verification
public import SymPlGH.Evaluation.Odd.Record.RootCoefficient
public import SymPlGH.Evaluation.Odd.Record.Compiler
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTwists

/-!
# The member at every vertex (Lemma 15.24)

Lemma 15.24 (the vertex table records the coupon and its role, all its reference labels, the pieces with old slots and
accumulated twists, and the component reached at its gap; for a step at `g` the preceding state is evaluated at the
inverse image under `α_g` of the required component, by Theorem 15.20), Theorem 15.20.

The members are moved by the slot permutations (`mv g`). A tree state read at a member `i` keys each of its vertices
at a member (`treeGapsOf`), in the order of `treeVertices`: a state coupon at `i`; both factors of a juxtaposition at
`i`; at an insertion of a state with label `g`, the vertices of the state before the insertion at the members they have
in the state read at `mv g⁻¹ i`, and the inserted state at `i`. A cap system keys each cap at `i` and the rest at
`mv g i`, `g` the label of the cap (`capGapsOf`, in the order of `capVerticesTw`). The key of a juxtaposed factor is the
member of the whole state: its fibre is read there, while it acts at the support reached at the right end of the first
factor (Section 15). A map of members commuting with the moves carries the keys (`treeGapsOf_map`, `capGapsOf_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {ι : Type} (mv : R.Perms → ι → ι)

/-- **The members at the vertices after a step** (Section 15): at an insertion of a state coupon with label `g`
the members of the state before the insertion, read at `mv g⁻¹ i` (`F`), and the inserted coupon at `i`; at any other
step the members of the state at `i`. -/
def stepGapsOf (F : ι → List ι) (i : ι) :
    ∀ {v w : List (Fin R.letters)} (B : Expr R.signature v w), Expr.Labels R.Perms R.readerCount B → List ι
  | _, _, .tensor (.tensor (.id _) (.coupon k)) (.id _), ℓ =>
      if R.signature.input k = [] then F (mv ℓ.2.1.2.2⁻¹ i) ++ [i] else F i ++ [i]
  | _, _, _, _ => F i

/-- **The member at every cap of a cap system** read at the member `i` (Lemma 15.24), in the order of
`capVerticesTw`: the cap at `i`, the rest at `mv g i`, `g` the label of the cap. -/
def capGapsOf : ι → ∀ {u w : List (Fin R.letters)} (c : Expr R.signature u w),
    Expr.Labels R.Perms R.readerCount c → List ι
  | i, _, _, .comp (.tensor (.tensor (.id _) (.coupon _)) (.id _)) rest, ℓ =>
      i :: capGapsOf (mv ℓ.2.1.2.1.2.2 i) rest ℓ.2.2
  | _, _, _, _, _ => []

/-- **The member at the vertex `n`**: the member at its gap, `i` beyond the vertices. -/
def gapAt (gs : List ι) (i : ι) (n : ℕ) : ι := gs.getD n i

/-! ### The members at the steps of a tree state without grows -/

variable {mv}

/-! ### The members at the caps of a cap system -/

end SymPlGH.Evaluation.Odd.Record
