module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Complex.Basic
public import SymPlGH.Decision.Even.Reading
public import SymPlGH.Evaluation.Odd.Fine.MergeReassembly

/-!
# The cable of a carrier through the copies of a frame over its merges (Lemma 15.17)

Lemma 15.17 (`F_R(X_)` is the direct sum over the position pairs `c` of the transported `X^c`, each
with its passage), Lemma 13.19 (opened points: the merges identify the opened frame unitarily with copies
of the frame, one for each choice of the slots).

Let `m c : T → T′` be isometries with orthogonal ranges summing to the identity (`MergeFamily`), `Ĉ` the passage of a
carrier `X` through an opened word `T × Yw` in the frame `T`, and `Π`, `Π′` the passages of `X` through the frames
`T` and `T′`, natural for the merges: `Π′ (1 ⊗ (m c ⊗ 1)) = (m c ⊗ 1) Π`. The passage through `T′ × Yw` is the sum
over `c` of the copies of `Ĉ` (`mergedLetter`), followed by `Π′`:

* `mergedLetter_merge`: each copy is carried by its merge;
* `mergedCable_merge`: **the cable `Old′ = mergedLetter Ĉ * Π′` is natural for the merges**:
  `Old′ (1 ⊗ (m c ⊗ 1)) = ((m c ⊗ 1) ⊗ 1) Old` with `Old = Ĉ Π`;
* `cable_merge_adjoint_of_family`: for any cables natural for all the merges, the adjoint form
  `Old (1 ⊗ (m c ⊗ 1)ᴴ) = ((m c ⊗ 1)ᴴ ⊗ 1) Old′`, by the orthogonality and the sum of the ranges alone (no unitarity);
* `mergedLetter_adjoint_mul`, `mergedLetter_mul_adjoint`, `mergedLetter_unitary`: the copies keep the initial and
  final projections of `Ĉ`; in particular they are unitary when `Ĉ` is.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {ι T T' X Yw : Type} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
  [Fintype X] [DecidableEq X] [Fintype Yw] [DecidableEq Yw]

/-- **Merges**: isometries with orthogonal ranges summing to the identity. -/
structure MergeFamily (m : ι → Matrix T' T ℂ) : Prop where
  orth : ∀ c c', (m c)ᴴ * m c' = if c = c' then 1 else 0
  sum : ∑ c, m c * (m c)ᴴ = 1

/-! ### Words beside the frames, and relabelled frames and words -/

end SymPlGH.Evaluation.Odd.Fine
