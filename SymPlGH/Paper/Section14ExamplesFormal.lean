module

public import SymPlGH.Paper.EvenWeightsExample

/-!
# The smallest instance of Section 14 as a formal instance: the algebra of a side

The smallest instance with a table of Section 14 is `C = (i^{xy})` on `ℤ/4` with sides, of period `8`, with the
weight `i^{j x²}` at the degree class `2j` on each shore. As a native presentation it is
`EvenWeights.evenWeightsPresentation` with the palette `EvenWeights.evenWeightsPalette`, which satisfies the hypotheses
of Lemma 13.7 (`EvenWeights.even_weights_data`) and has finite type at the four-leg neutral
contour of either shore (`EvenWeights.evenWeights_finite`).

The algebra of a side is, in the library, the span of the atoms of the code of the least expectation of a native
uniform code model of that side (`NativeUniformCodeModel.codeAtoms`). This file states its inclusion in
`span{I, X²}` for the instance (`smallest_sideAlgebra_le`), on either shore.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Examples14

open SymPlGH.TwoSorted SymPlGH.Paper.EvenWeights

/-- **The algebra of a side of the smallest instance lies in `span{I, X²}`** (Section 14, the paragraph "The
algebras of the sides", the inclusion from Lemma 13.7): for the instance `(i^{xy})` on
`ℤ/4` with the weights `i^{j x²}`, on either shore, the span of the atoms of the code of every native uniform code
model of a colour wire covering the shore lies in the span of the identity and of the translation `X²` by `2`. -/
theorem smallest_sideAlgebra_le {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {colour : I ↪ Fin 4 ⊕ Fin 4} {side : Bool}
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (C : NativeUniformCodeModel evenWeightsPalette side colour evenWeightsEmbed) :
    C.codeAtoms.code ≤ Submodule.span ℂ {(1 : Matrix I I ℂ), wireTranslationTwo colour} :=
  evenWeights_code_le_span complete C

end SymPlGH.Paper.Examples14
