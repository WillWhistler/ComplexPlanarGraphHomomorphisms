module

public import SymPlGH.Evaluation.Ordinary.LabelledFibre

/-!
# Constant parity of a field line

Lemmas 17.8 and 17.16 and Theorem 17.23.

Take `J₀` to be the labels `L_k p_y` with `k` in the complement `K` of Lemma 17.16. This is a
transversal of the fermion pairs because the stabiliser of a label lies in `K` (Lemma 17.16). With
this choice the fibre grading of the carrier is the reading of the old parity
`P_V`, a generated map. Then the vector `l_b` of a field line (Lemma 17.16) has one parity for every
right label `b`, and the degree `p_b + p_c` of the line exchange `D_(bc)` of Lemma 17.19 is zero
(`LabelledSuperFibre.line_parity_const`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (S : LabelledSuperFibre F J₀ line neutral evenSort reader)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- A labelled superfibre is faithful: two maps with the same fibre maps at all labels are equal. -/
theorem LabelledSuperFibre.eq_of_map_eq {X Y : Word L} (f g : F.homSpan X Y)
    (h : ∀ a b, S.map f a b = S.map g a b) : f = g := by
  have hz : f + (-1 : ℂ) • g = 0 := S.faithful _ fun a b => by
    rw [S.map_add, S.map_smul, h]; simp
  have : f = -((-1 : ℂ) • g) := eq_neg_of_add_eq_zero_left hz
  rw [this]; apply Subtype.ext; simp

end SymPlGH.Evaluation.Ordinary
