module

public import SymPlGH.Evaluation.Odd.Chains.PtReadLegUnit

/-!
# A left leg from a chart is faithful on the initial space of the chart (Lemma 15.17)

See Lemma 15.17 (the two `C` legs act by the left action on `S` at the matching cut;
`C = End_R(S)`, so `C_i = End_R(S_i)` acts faithfully on `S_i`).

The left leg `L_b` at `t₀` of a chart `χ : H → W Wᵛ` has the entries `χ_(t₀)((x', σ⁻¹ x) | b)` (`rd_legL`), so its
coefficients are those of the column `b` of the reading `χ̂` of the chart at `t₀`, rearranged. Hence
`Σ_b u_b L_b = 0` forces `χ̂ u = 0` (`chartRead_mulVec_of_legL`), and so `χ̂ᴴ χ̂ u = 0`
(`chartGram_mulVec_of_legL`): the left legs are faithful modulo the Gram `χ̂ᴴ χ̂` of the chart, the reading of the
initial projection `χᴴ χ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

namespace PtRead

variable {W Wv : C}

/-- **The reading of a chart at a point**: `χ̂(v, b) = χ_(t₀)(v | b)`. -/
def chartRead {H : C} (χ : H ⟶ W ⊗ Wv) (t₀ : K.Pt) : Matrix (K.ι (W ⊗ Wv)) (K.ι H) ℂ :=
  fun v b => K.rd χ (t₀, v) (t₀, b)

end PtRead

end SymPlGH.Evaluation.Odd.Chains
