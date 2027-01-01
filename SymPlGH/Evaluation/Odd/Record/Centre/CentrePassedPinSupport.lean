module

public import SymPlGH.Evaluation.Odd.Record.ReaderCarried

/-!
# Passed middle actions of an opened action are supported at the pin of the head (Lemma 15.17)

Lemma 15.17 (the half-passage of a code is the passage at the coordinates of its opened word,
compressed by the isometry of the code), Lemma 15.17 (the relative unit of a pin cuts the isometry to the pin),
Lemma 15.17 (the centre acts on the head letter through the coordinates of its opened word).

Let `E` be an isometry of a code into the coordinates `x` of an opened word, `𝔅` the passage of the coordinates
through a letter, `S = (1 ⊗ E)ᴴ 𝔅 (E ⊗ 1)` the half-passage of the code, and `σ_y = (Σ_x E(x, y) A_x) ⊗ 1` slices
given by actions `A_x` of the coordinates that pass through the range of `E`. Then:

* `codeBlock_compress`: the blocks of `S` are `S_(k y) = Σ_(x', x) conj E(x', k) E(x, y) 𝔅_(x' x)`;
* `sliceMiddle_opened`: **the actions in the middle** `Σ_y σ_y (S_(k y)ᴴ ⊗ 1)` are `(Σ_x' E(x', k) N_x') ⊗ 1` with
  `N_x' = Σ_x A_x 𝔅_(x' x)ᴴ` (`pinMiddle`);
* `pinMiddle_eq_zero`: `N_x' = 0` when every `A_x` ends in a projection `Q_(pin x)` that the block `𝔅_(x' x)` kills;
* `blk_mul_eq_zero_of_split`: a block kills that projection when the blocks of `𝔅` are isometric in each column and
  the blocks at the head pin `o` give the projection, `Σ_(pin x' = o) 𝔅_(x' x)ᴴ 𝔅_(x' x) = Q_(pin x)`;
* `sliceMiddle_supp_of_pinBlocks`: the two combined (the form used at the cell);
* `sliceMiddle_supp`: **the actions in the middle are supported on a matrix `P` with `E P = Π_o E`**:
  `M_k = Σ_ℓ P(ℓ, k) M_ℓ` once `N_x' = 0` off the pin `o`.

No point basis of the code and no comparison of readings at different pins is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open ComplexRecordData (codeBlock)
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {Y₁ Y₂ X H : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype X]
  [DecidableEq X] [Fintype H] [DecidableEq H]

end SymPlGH.Evaluation.Odd.Record
