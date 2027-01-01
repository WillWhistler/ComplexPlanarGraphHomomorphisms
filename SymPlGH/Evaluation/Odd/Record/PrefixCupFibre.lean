module

public import SymPlGH.Evaluation.Odd.Record.PrefixCupStep
public import SymPlGH.Evaluation.Odd.Record.InsertStepFacts
public import SymPlGH.Evaluation.Odd.Record.JuxtaposeStep
public import SymPlGH.Evaluation.Odd.Record.GapJuxtGeneral
public import SymPlGH.Evaluation.Odd.Record.HullProduct

/-!
# The fibre of the density of a prefix of a cap system

Lemma 15.23 (a cap test covering several disjoint consecutive intervals of a
longer word is the identity on the missed positions times the interval operators; each connected
interval of removed positions carries a full cup diagram, with the identity on the remaining positions).

A product of block spinors placed with basis vectors on the other positions (`placedC`) is the block product of the
blocks followed by one block on each other position, the basis vector there (`placedC_eq_blkProd`): the Koszul sign
of carrying the blocks past the earlier other positions is the cross term of the concatenated orders, and the other
positions, in increasing order, carry no sign among themselves (`invSum_sorted`).

The fibre step of the prefix densities (`prefix_fibre_step`) compares, entry by entry, the placed products of the
rest, transported by the passage unitaries on the positions before the gap and with the block of the cap put in the
gap, with the placed products after the cap. Each transported product is a common factor times the transported basis
vectors of the other positions (`gapSpinor_transport_placedC_split`); summed over the basis tuples, these give the
indicator of the agreement of the two indices on the other positions times the number of basis tuples at the blocks,
because the passage unitaries are unitary (`sum_dval_old`). The placed products after the cap give the same indicator
times their own number (`sum_placedC_mul_star`), and on that indicator their products agree with those of the common
factors: the Koszul sign of the cap's block against the other positions is the same at both indices, by the
homogeneity of the blocks, and the phases of the moved blocks have modulus one (`placedC_capStep_sq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open SymPlGH.Evaluation.Odd.Overlap (sgn)
open scoped BigOperators

/-! ### The placed products without blocks -/

/-! ### Sums over the basis tuples of a word -/

/-! ### Linearity of the operations on fibres -/

namespace VerificationData

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws}

/-! ### The fibre step: the common factor, the basis vectors of the other positions, and the signs -/

/-- **A transported basis vector at a position**: the column `k` of the passage unitary there before the gap, the basis
vector itself after it, read at the index `a`. -/
def dval (V : VerificationData R laws) {h : R.Perms}
    (Wg : (p : Fin V.pieces) → Matrix (Fin (V.spin (V.pieceTw h p))) (Fin (V.spin p)) ℂ)
    (Wl : List (Fin V.pieces)) (q k a : ℕ) : ℂ :=
  if hq : q < Wl.length then V.wExt Wg Wl[q] a k else if a = k then 1 else 0

end VerificationData

end SymPlGH.Evaluation.Odd.Record
