module

public import SymPlGH.Evaluation.Odd.Record.ParityKeys
public import SymPlGH.Evaluation.Odd.Record.JuxtaposeStep
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead
public import SymPlGH.Evaluation.Odd.Record.BlockDiagram
public import SymPlGH.Evaluation.Odd.Record.BendingDensitySteps
public import SymPlGH.Evaluation.Odd.Record.GapMembers

/-!
# The blocks of a tree state with the parity keys, along its construction

Theorem 15.20, Lemma 15.17, Lemma 15.24 (the vertex table records the component reached at its gap).

The block list of a tree state read with the keys with parities (`treeBlockListP` at `keyP`), each vertex `n` read at
the component `zs n` reached at its gap, along the four constructions of a tree state without grows:

* a state coupon: one block at the coupon, its labels, the component at its gap and the fresh keys (piece, `1`, `0`)
  (`blocksP_state`);
* a reader: the blocks do not change (`blocksP_read`);
* a juxtaposition: the blocks of the two factors, the second shifted (`blocksP_tensor`); no slot line passes the
  outputs of the other factor, so the parities do not change.

The insertion is `keysP_insertMove` (ParityKeys). The blocks depend on the components only at the vertices
(`blocksP_congr`). At a member `i` of a family the components are those of the members reached at the gaps
(`famTreeGaps`, by `treeGapsOf`): a state coupon is read at `i`, a reader keeps them, both factors of a juxtaposition
are read at `i`, and at an insertion with label `g` the vertices of the state before it keep the members they have at
`mv g⁻¹ i` while the inserted coupon is keyed at `i`. The parity of a compressed coupon at a member is `CoupParity`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
  (K : V.TreeKeyTableP) (E : V.ParityTable)

/-- The block list of a tree state on a word of pieces, with the keys with parities, the vertex `n` read at the
component `zs n` reached at its gap. -/
abbrev blocksP (U : List (Fin V.pieces)) {w : List (Fin R.letters)} (t : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount t) (zs : ℕ → V.avail) : List (Fin V.blockCount × List ℕ) :=
  treeBlockListP R.slotAct (V.keyP K E U (treeVertices R.slotAct t ℓ) (treePassers R.slotAct t ℓ) zs) t ℓ

/-- **A choice of the component reached at the gap of every vertex** of every tree state read on every word of
pieces (Section 15): the vertex `n` of the tree state `t` with the labels `ℓ` on `U` is read at `G U t ℓ n`. -/
abbrev TreeGapFn :=
  List (Fin V.pieces) → ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w),
    Expr.Labels R.Perms R.readerCount t → ℕ → V.avail

/-! ### The members keyed at the vertices at a member of a family -/

end VerificationData

end SymPlGH.Evaluation.Odd.Record
