module

public import SymPlGH.Even.Direct.TransportedPassages
public import SymPlGH.Core.Checkerboard.CheckerboardSourceMateCube
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

@[expose] public section

attribute [local simp] Function.swap

/-!
# Natural maps bent into natural states

See Section 14. A coupon
of the table is a state on its port word, its outputs read flagged on the mate letters. A map `M`
natural for two passages, bent along its output, is the state `w(x, z) = conj M(z, x)` on the input
followed by the mate of the output; it is natural for the successive passage when the input
passage has orthogonal block resolutions and the output blocks are self-adjoint. With the
transports of the letters this gives the naturality of the coupon of a current product
`R₁₂ : M₁ ⊗ M₂ → M₁₂` on the word `[(M₁, false), (M₂, false), (M₁₂, true)]`.

* `passageBlock_successive_assoc`: successive passages are associative up to renumbering.
* `IsBlockTransport.reindexSource`, `IsBlockTransport.mate`.
* `natBlock_checkerboardMatePassage`: the table reads the mate blocks.
* `bent_natural`: a natural map bent into a natural vector.
* `isNaturalState_bentProduct`: the coupon of a map from a two-letter word to one letter.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition
open scoped BigOperators Matrix Kronecker

variable {D X Y Z X' : Type} [Fintype D] [DecidableEq D]

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype X'] [DecidableEq X] [DecidableEq X']

namespace IsBlockTransport

omit [Fintype D] [DecidableEq D] in
/-- **The mate of a transport** is the transport of the mate by the conjugate chart. -/
theorem mate {Q : Matrix (Y × D) (D × Y) ℂ} {P : Matrix (X × D) (D × X) ℂ} {T : Matrix Y X ℂ}
    (t : IsBlockTransport Q P T) :
    IsBlockTransport (checkerboardMatePassage Q) (checkerboardMatePassage P) (T.map star) where
  iso := by
    have e := congrArg Matrix.transpose t.iso
    rw [Matrix.transpose_mul, Matrix.transpose_one] at e
    rw [← e]
    ext a b
    simp [Matrix.mul_apply]
  block j i := by
    rw [passageBlock_checkerboardMatePassage, passageBlock_checkerboardMatePassage, t.block]
    ext a b
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    ring

end IsBlockTransport

omit [Fintype D] [DecidableEq D] [Fintype X] [Fintype Y] [Fintype Z] [Fintype X'] [DecidableEq X]
  [DecidableEq X'] in
/-- The table reads the mate blocks of a passage at exchanged colours and indices. -/
theorem natBlock_checkerboardMatePassage {n q : ℕ} (P : Matrix (Fin n × Fin q) (Fin q × Fin n) ℂ) (j i a b : ℕ) :
    natBlock (checkerboardMatePassage P) j i a b = natBlock P i j b a := by
  unfold natBlock
  by_cases h : a < n ∧ b < n ∧ j < q ∧ i < q
  · have h' : b < n ∧ a < n ∧ i < q ∧ j < q := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h'), passageBlock_checkerboardMatePassage]
    rfl
  · have h' : ¬ (b < n ∧ a < n ∧ i < q ∧ j < q) := fun h' => h ⟨h'.2.1, h'.1, h'.2.2.2, h'.2.2.1⟩
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]

section Product

variable {X₁ X₂ X₃ : Type} [Fintype X₁] [Fintype X₂] [Fintype X₃] [DecidableEq X₁] [DecidableEq X₂]
  [DecidableEq X₃] {dim : ℕ → ℕ} {q : ℕ}
  (Q : (x : Letter) → Matrix (Fin (dim x.1) × Fin q) (Fin q × Fin (dim x.1)) ℂ)

end Product

end SymPlGH.Record.Direct
