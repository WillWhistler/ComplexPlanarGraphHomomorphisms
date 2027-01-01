module

public import SymPlGH.Evaluation.Odd.Fine.LtensorPinSlices

/-!
# The slice of a padded block by the return block of the left pad (Lemma 15.17)

Lemma 15.17 (the left tensor rule of the reading at the last pair of slots moves the pin through
the passage of the letters on the left), Lemma 15.17 (the pads `S = eW`, `Sᵛ = Wᵛe` of the matching cut).

For a word `M w H` read at a pin `p`, with `M` the left pad, `H` the right pad and a pin-diagonal map `g` on the middle
word, the reading of `(M ◁ g) ▷ H` is `ltensorMat c_(Mw) K_H · rtensorMat (ltensorMat c_M g · rtensorMat K_M)`.
Its block at `p` mixes the blocks of `g` at every pin reached from `p` through `M`. The slice by the block
`u₀ = u_(p p)` of the passage of `M` on the left isolates the block of `g` at `p`:

* `padSlice_pointBlock`: **`(u₀ ⊗ 1 ⊗ 1) · block_p ((M ◁ g) ▷ H) = (u₀ K_(M,p)) ⊗ block_p (g ▷ H)`**, after the
  reassociation of the coordinates, for magic passages of `M` and of `M w` whose blocks are the successive blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {ZM Zu Zw ZH : Type} [Fintype ZM] [DecidableEq ZM] [Fintype Zu]
  [DecidableEq Zu] [Fintype Zw] [DecidableEq Zw] [Fintype ZH] [DecidableEq ZH]

/-- A pin-diagonal matrix takes the coordinates over a pin only to coordinates over that pin. -/
theorem pinDiag_rowCut {A B : Type} {f : Matrix (X × A) (X × B) ℂ}
    (hf : ∀ x x' u w, x ≠ x' → f (x, u) (x', w) = 0) (p : X) : RowCut p f :=
  fun a x b hx => hf p x a b (Ne.symm hx)

/-- The block at a pin of a product of pin-diagonal matrices is the product of the blocks. -/
theorem pointBlock_mul_pinDiag {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {f : Matrix (X × A) (X × B) ℂ}
    (hf : ∀ x x' u w, x ≠ x' → f (x, u) (x', w) = 0) (g : Matrix (X × B) (X × E) ℂ) (p : X) :
    pointBlock p (f * g) = pointBlock p f * pointBlock p g :=
  pointBlock_mul_of_rowCut (pinDiag_rowCut hf p) g

end SymPlGH.Evaluation.Odd.Fine
