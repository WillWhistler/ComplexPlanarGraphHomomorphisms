module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.RolesLine

/-!
# The configuration-free letters on transition coordinates

A unital star isomorphism of two matrix blocks has an implementing unitary, which is homogeneous; old parity
travels with its grade by naturality, so on matrix factors only fixed parity twists remain; and a field line is left
untagged, its right label specifying its left label and its one homogeneous coordinate (Lemma 17.27).

The letters of the plain roles and of the root are fixed matrices on the strand coordinates. A
transition-keeping letter is block-diagonal in the transition, with a matrix `W g` on the matrix
indices at the transition `g`, and the identity on the ghost coordinates (`keepL`). Graded letters
multiply by the convolution of their blocks (`gradedL_mul`), so `keepL` is multiplicative
(`keepL_mul`) and invertible when every block is (`keepL_leftInv`); it keeps transitions
(`keepLetter_keepL`) and is homogeneous of shift zero when its blocks are (`homogMat_keepL`). A unit,
counit or line cup is a graded letter at one transition (`moveL`), nonzero when its matrix is
(`gradedL_moveL_ne_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {K : Type} [Field K]

/-- The ghost coordinates: the identity off the range of the coordinates. -/
def ghostL : Matrix (Fin sd) (Fin sd) K := Matrix.diagonal fun c => if dec crd c = none then 1 else 0

/-- The convolution of two families of blocks. -/
def convL (F F' : G → G → Matrix (Fin n) (Fin n) K) : G → G → Matrix (Fin n) (Fin n) K :=
  fun g' g => ∑ h, F g' h * F' h g

/-- **A transition-keeping letter**: the block `W g` at the transition `g`, the identity on ghosts. -/
def keepL (W : G → Matrix (Fin n) (Fin n) K) : Matrix (Fin sd) (Fin sd) K := gradedL crd (blockL id W) + ghostL crd

variable (par : Fin sd → ZMod 2) (parI : Fin n → ZMod 2)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
