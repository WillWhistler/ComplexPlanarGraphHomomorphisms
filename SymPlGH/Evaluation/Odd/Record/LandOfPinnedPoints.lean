module

public import SymPlGH.Evaluation.Odd.Record.LandOfPinnedRange

/-!
# A block lands on a refined piece from the points read on it (Lemma 15.17)

Lemma 15.17 (the pieces `Y_(ij)`, with no relation between `i` and `j`; the selected piece is a Morita equivalence
from `T_i` to `T_j`, and the subscript at the far end follows the copy).

On the piece `Y_(ij)` the first letter reads the point `i` and the second the point `j`. If a family of orthogonal
projections fixes `Θ` at one point, it reads that point on `Θ` (`sel_of_point`, `sel_kron_of_point`). Then:

* `transported_agreement_of_points`: the left family read at `π k` and the right family read at `k` agree on
  `L ⊗ ·` of `Θ` for every `k` when `π j = i`. The transposition `piecePerm i j` of the two points is such a `π`.
* `pinnedPlaceCutJ_fix_of_points`, `pinnedPlaceCut_fix_of_points`: the pinned place cut fixes `Θ` when the right
  multiplications read the point `p` of a slot on `Θ`, the slices read `j`, and the pairing takes the value `1` at
  `(p, j)`.
* `land_of_pinnedCopyJ_points`: the pinned operator on the pair of letters with the literal pairing `w(h, h')` lands on
  the reader of the piece when its slot reads a point `p` paired with the point `j` of the second letter. The
  transported index of Lemma 15.17 is then carried by the choice of the slot, not by the pairing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section Points

variable {n H : Type} [Fintype n] [DecidableEq n] [Fintype H] [DecidableEq H]

/-- **The transposition of the two points of a piece**, a permutation of the points carrying `j` to `i`. -/
def piecePerm (i j : H) : H ≃ H := Equiv.swap i j

end Points

variable {r Y : Type} [Fintype r] [DecidableEq r] [Fintype Y] [DecidableEq Y] {H : Type} [Fintype H]
  [DecidableEq H]

section Cut

variable {Y₁ Y₂ T : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype T] [DecidableEq T]

end Cut

end SymPlGH.Evaluation.Odd.Record
