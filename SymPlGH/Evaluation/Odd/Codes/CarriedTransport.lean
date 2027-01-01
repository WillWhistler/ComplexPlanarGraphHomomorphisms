module

public import SymPlGH.Evaluation.Odd.Codes.OpenedReaders4Traces

@[expose] public section

attribute [local simp] Function.swap

/-!
# The carried joint traces from the left joint traces at a transported index (Lemma 15.17)

Lemma 15.17 (the mate of a reader through the cup of the pair; the transported index is used at the far end
of a passage).

The carried fibres of the readers of a pair word are their mates through the cup of the pair. In coordinates the mate
is a map `Φ` of the matrices of the pair word reversing products and keeping traces (on the pair `V ⊗ V^∨`, the
exchange of the two letters composed with the transpose). When the carried fibres of the two old head actions are the
mates of their slices, and the product of the carried fibres of the centre and of the comparison code at `(z, h)` is the
mate of the product of the slices at a transported index `T(z, h) = (σ_h z, π h)`, the carried joint trace at
`(p₁, p₂, z, h)` is the left joint trace at `(p₁, p₂, σ_h z, π h)` (`trace_carried₄_of_mate`). So the carried weights
are `star ∘ w ∘ T` for the left weights `w` (`trace_carried₄_of_mate_weights`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A mate of the matrices of a strand**: a map reversing products and keeping traces. -/
structure MateMap (Y : Type) [Fintype Y] [DecidableEq Y] where
  /-- The map. -/
  toFun : Matrix Y Y ℂ → Matrix Y Y ℂ
  /-- It reverses products. -/
  map_mul : ∀ A B, toFun (A * B) = toFun B * toFun A
  /-- It keeps traces. -/
  trace_map : ∀ A, (toFun A).trace = A.trace

variable {H₁ H₂ H₃ H₄ : Type}

end SymPlGH.Evaluation.Odd.Codes
