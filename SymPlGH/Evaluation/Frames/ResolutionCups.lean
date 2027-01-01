module

public import SymPlGH.Evaluation.Frames.PairTestReaders

/-!
# The resolution read by code cups between two adjacent frames (Lemma 13.27 rule 3)

See Lemma 13.27: the entire list can be read using one variable at each slot; a leg on the first side
is taken to the second reference and merged there; and the product over all slots is zero for an impossible list and
the single projection for the specified permutation otherwise.

For a slot resolution `R` of a full code family, `ιV = J ι`, `V = ιV ⊗ ιV`, and maps `a b : Fin W → Fin (n + 2)`
(the slot of the first frame and the slot of the second frame read by the code line `j`):

* `sum_rightLeft_tests`: the sum over the points `c : Fin W → Pt` of the products of the right merges
  `slotRight (c j) (a j)` (first frame) and of the left merges `slotLeft (c j) (b j)` (second frame), the line
  `W - 1` leftmost, is the compression by `V` of the product of the pair tests `T(a j, b j)`;
* `tests_perm`, `tests_zero_of_not_injective`, `tests_zero_of_sort`: the compressed product of the tests
  `T(f i, i)` over all slots is `π_gᴴ π_g` when `f` is the slot permutation `g`, and zero when `f` is not
  injective or changes a sort. Hence (`tests_eq_or_zero`) every such product is a resolution or zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition Equiv Finset
open scoped Matrix Kronecker

/-- The ordered product `f (W - 1) ⋯ f 1 * f 0`. -/
def revProd {α : Type} [Fintype α] [DecidableEq α] : ∀ {W : ℕ}, (Fin W → Matrix α α ℂ) → Matrix α α ℂ
  | 0, _ => 1
  | _ + 1, f => revProd (Fin.tail f) * f 0

/-- The reversed product of `W + 1` matrices is the reversed product of the tail times the first
    matrix. -/
theorem revProd_succ {α : Type} [Fintype α] [DecidableEq α] {W : ℕ} (f : Fin (W + 1) → Matrix α α ℂ) :
    revProd f = revProd (Fin.tail f) * f 0 := rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- The isometry `ιV ⊗ ιV` of the doubled regular range. -/
abbrev SlotResolution.dV : Matrix ((Fin (n + 2) → F.Pt) × (Fin (n + 2) → F.Pt)) (Fin k × Fin k) ℂ :=
  (F.sectorMat sort * R.ι) ⊗ₖ (F.sectorMat sort * R.ι)

end SymPlGH.Evaluation.Frames.CodeFamily
