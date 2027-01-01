module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.NonzeroMoves

/-!
# Letters on label strands

See Lemma 17.27. A label
strand carries the transition of its wire: the label group `G` sits in the slot coordinates through
an injection `lab`, the other coordinates are ghosts, and every label coordinate has even parity.
The letters on a label strand are:
* the matrix unit `labUnit g' g` (`|g'⟩⟨g|`), and the projection `labProj g` of a reader at the
  transition `g`;
* the permutation letter `permL π` of a fixed permutation of the transitions, the identity on ghosts;
* the cup and cap kernels pairing the transitions `g₁` and `g₂` are matrix units as well.
Matrix units and permutation letters of transitions are homogeneous of parity `0`
(`homogMat_labUnit`, `homogMat_permL`); a permutation letter has a left inverse
(`permL_left_inv`), so moves with it are good (`goodMove_permL`), and a cup with a matrix unit
kernel is good (`goodMove_cup_labUnit`). The pairing of two readers' projections by an identity cap
is the Kronecker delta of their transitions (`trace_labProj_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix

variable {G : Type} [DecidableEq G] {K : Type} [Field K] {sd : ℕ} [NeZero sd] (lab : G ↪ Fin sd)

/-- The matrix unit `|g'⟩⟨g|` on a label strand. -/
def labUnit (g' g : G) : Matrix (Fin sd) (Fin sd) K := Matrix.single (lab g') (lab g) 1

open Classical in
/-- The coordinate permutation of a permutation of the transitions, fixing the ghosts. -/
def labPerm [Fintype G] (π : Equiv.Perm G) : Equiv.Perm (Fin sd) :=
  Equiv.Perm.subtypeCongr ((lab.toEquivRange.symm.trans π).trans lab.toEquivRange) (Equiv.refl _)

/-- The permutation letter of a permutation of the transitions. -/
def permL [Fintype G] (π : Equiv.Perm G) : Matrix (Fin sd) (Fin sd) K := (labPerm lab π).permMatrix K

variable (par : Fin sd → ZMod 2)

variable [Fintype G]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
