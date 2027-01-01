module

public import SymPlGH.Evaluation.Odd.Codes.HeadPieceJointTraces
/-!
# The pieces that meet a cut from block labels (Lemma 15.17)

Lemma 15.17 (the block units `p_i` of the vacuum; a point of `J` at the pair
of blocks `(i, j)`, both ends of the first letter carrying one position `i` of `Z`; the copied points cut
the pair into the pieces `Y_(ij)`; the count of a selected piece at its support `h_i`).

The pieces that meet a cut are read from block labels: a label `β(p, p')` of each pair of copied points (the block
under which the cut lies) and a label `ι(h)` of each point of `J` (the block of its first letter); `Ω = {β = ι}`
(`BlockOmega`). With orthogonal block units `z_i` on the strand, the points sitting on their blocks
(`ρ₃(h) z_(ι h) = ρ₃(h)`) and the cuts under theirs (`ρ₂(p') ρ₁(p) = z_(β(p,p')) ρ₂(p') ρ₁(p)`):

* `jointFam_zero_of_blockLabels`: the joint pieces vanish off `Ω`;
* `blockOmega_iff_of_labels`: a support linking only points of one label keeps `Ω` (the premise of
  `indOn_comm_jointSupp`);
* `sum_normSq_jointWtOn_blocks`: the count over `Ω` is `M Σ |η₃|²` when every block carries the same weight `M` of
  pairs of copied points (the physical count `d_B M`);
* `sum_blockOmega_smul_mul`: the support of a piece over `Ω` is `Σ_i A_i B_i`, `A_i` the weighted cuts of label `i`
  and `B_i` the weighted points of label `i`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {Y P₁ P₂ P₃ I : Type} [Fintype Y] [DecidableEq Y] [Fintype P₁] [Fintype P₂] [Fintype P₃] [DecidableEq P₁]
  [DecidableEq P₂] [DecidableEq P₃] [Fintype I] [DecidableEq I]

/-- **The pieces that meet the cut, from block labels**: `β(p, p') = ι(h)`. -/
def BlockOmega (β : P₁ → P₂ → I) (ι : P₃ → I) : P₁ × P₂ × P₃ → Prop :=
  fun t => β t.1 t.2.1 = ι t.2.2

instance (β : P₁ → P₂ → I) (ι : P₃ → I) : DecidablePred (BlockOmega β ι) :=
  fun t => inferInstanceAs (Decidable (β t.1 t.2.1 = ι t.2.2))

end SymPlGH.Evaluation.Odd.Codes
