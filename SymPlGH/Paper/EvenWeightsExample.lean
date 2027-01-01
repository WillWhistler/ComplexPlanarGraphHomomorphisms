module

public import SymPlGH.Paper.EvenWeightsFinite
public import SymPlGH.Paper.OrderEight.Value

/-!
# The example of Lemma 13.7: `i^{xy}` with the weights `i^{j x²}`

The matrix `C = (i^{xy})` on `ℤ/4` with sides, over the Gaussian rationals, of period `8`, with
one field `i^{x²}` of degree class `2` on each shore (`evenWeightsPresentation`,
`evenWeightsPalette`). A vertex of degree class `2j` carries `j` copies of the field, the weight
`i^{j x²}`; no vertex has an odd degree class. The weights depend on the colour modulo `2` only and
are quadratic phases, so the presentation satisfies the hypotheses of the step
(`even_weights_data`) and has finite type at the four-leg neutral contour of either shore
(`evenWeights_finite`). Hence, for the least expectation of a wire of either shore, the span of
the atoms lies in the span of the identity and of the translation by `2`
(`evenWeights_code_le_span`): at most two labels, and if two, the cosets of `{0, 2}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EvenWeights

open SymPlGH.TwoSorted SymPlGH.Paper.OrderEight SymPlGH.Paper.QuadraticPhase

/-- The field `x ↦ i^{x²}` on `ℤ/4`, over the Gaussian rationals. -/
def squarePhase (x : ZMod 4) : GaussianRat := gaussI ^ (x * x).val

/-- The entry `i^{xy}` over the Gaussian rationals. -/
def gaussPhase (x y : ZMod 4) : GaussianRat := gaussI ^ (x * y).val

/-- **The presentation of the example**: `C = (i^{xy})` on `ℤ/4` with sides, and the field
`i^{x²}` on each shore. -/
def evenWeightsPresentation : Presentation 4 4 where
  field := gaussianField
  block x y := gaussPhase x y
  leftFields := [squarePhase]
  rightFields := [squarePhase]

/-- **The palette of the example**: period `8` on both shores, the field of class `2`. -/
def evenWeightsPalette : ResiduePalette evenWeightsPresentation where
  leftOrder := 8
  rightOrder := 8
  leftPositive := by norm_num
  rightPositive := by norm_num
  left_grade _ := 2
  right_grade _ := 2
  leftGrade_lt _ := by norm_num
  rightGrade_lt _ := by norm_num

/-- The embedding of the Gaussian rationals into `ℂ` sending `i` to `Complex.I`. -/
def evenWeightsEmbed : evenWeightsPresentation.field.K →+* ℂ := toComplex.toRingHom

theorem evenWeightsEmbed_pow (n : ℕ) : evenWeightsEmbed (gaussI ^ n) = Complex.I ^ n := by
  change toComplex (gaussI ^ n) = _
  rw [map_pow, toComplex_gaussI]

theorem evenWeightsEmbed_squarePhase (x : ZMod 4) :
    evenWeightsEmbed (squarePhase x) = phase x x := by
  unfold squarePhase phase
  rw [evenWeightsEmbed_pow]

theorem squarePhase_add_two (x : ZMod 4) : squarePhase (x + 2) = squarePhase x := by
  unfold squarePhase
  congr 2
  revert x; decide

/-- **The example satisfies the hypotheses of Lemma 13.7.** -/
theorem even_weights_data :
    EvenWeightsData evenWeightsPresentation evenWeightsPalette evenWeightsEmbed where
  block x y := evenWeightsEmbed_pow _
  leftOrder_even := ⟨4, rfl⟩
  rightOrder_even := ⟨4, rfl⟩
  leftGrade_even _ := ⟨1, rfl⟩
  rightGrade_even _ := ⟨1, rfl⟩
  leftField i x := by
    fin_cases i
    exact congrArg evenWeightsEmbed (squarePhase_add_two x)
  rightField i x := by
    fin_cases i
    exact congrArg evenWeightsEmbed (squarePhase_add_two x)

/-- **Finite type of the example** at the four-leg neutral contour of either shore, from its
quadratic type (Lemma 11.3(ii)). -/
theorem evenWeights_finite (side : Bool) :
    (ResidueBoundaryGadget.rays evenWeightsPalette (operatorContour
      (MarkedRectangularOperator.neutralChannelWord side)
      (MarkedRectangularOperator.neutralChannelWord side))).Finite := by
  refine finite_rays_of_isQuadraticMark even_weights_data.block (fun i => ?_) (fun i => ?_) side
  all_goals
    fin_cases i
    show IsQuadraticMark fun x : ZMod 4 => evenWeightsEmbed (squarePhase x)
    rw [show (fun x : ZMod 4 => evenWeightsEmbed (squarePhase x)) = fun x => phase x x from
      funext evenWeightsEmbed_squarePhase]
    exact isQuadraticMark_phase_self

/-- **The labels of the colour wire in the example** (Section 13.4, Lemma 13.7): for
`C = (i^{xy})` on `ℤ/4` with sides, of period `8`, with the weight `i^{j x²}` at the degree class
`2j` and no weight at the odd classes, the span of the atoms of the code of the least expectation
of a wire of either shore lies in the span of the identity and of the translation by `2`: there
are at most two labels, and if two, they are the cosets of `{0, 2}`. -/
theorem evenWeights_code_le_span {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {colour : I ↪ Fin 4 ⊕ Fin 4} {side : Bool}
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (C : NativeUniformCodeModel evenWeightsPalette side colour evenWeightsEmbed) :
    C.codeAtoms.code ≤ Submodule.span ℂ {(1 : Matrix I I ℂ), wireTranslationTwo colour} :=
  code_le_span_wireTranslationTwo even_weights_data complete C (evenWeights_finite side)

end SymPlGH.Paper.EvenWeights
