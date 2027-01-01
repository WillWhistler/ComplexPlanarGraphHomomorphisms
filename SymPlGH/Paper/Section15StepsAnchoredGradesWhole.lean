module

public import SymPlGH.Paper.Section15StepsGrades
public import SymPlGH.Paper.Section15StepsComponentsClosure

/-!
# Lemma 15.28, every part as printed

* `lemma_15_28`: **Lemma 15.28** (Step 3: the coefficients of an anchored unitary; the label wires of the grades),
  the parts (i) to (v) together: (i) the coefficients of an anchored unitary lie in `𝒜`
  (`fine_anchoredUnitary`); (ii) so do those of a transported projection `U (1 ⊗ q) U^*`
  (`fine_transportedProjection`); (iii) the square of the self-passage of the fine classes has its coefficients in
  `𝒜` (`fine_selfPassage_square`), and the label wires of `𝒜_L` and `𝒜_R` join the family of the coarse classes
  (`fine_gradeLabels`), a numbering being adjoined; (iv) the parts `Π_γ` are orthogonal projections with the sum `1`
  that commute with the two actions (`numberedParts`) and with every passage of the fine classes
  (`fine_numberedParts_pass`); (v) the components of the unit (`components`, `component_passes`) and the closures,
  scalars on each component (`closure_scalar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

/-- **Lemma 15.28**, the parts (i)–(v) as printed: (i) `fine_anchoredUnitary`; (ii) `fine_transportedProjection`;
(iii) `fine_selfPassage_square` and `fine_gradeLabels`; (iv) `numberedParts` and `fine_numberedParts_pass`;
(v) `components`, `component_passes` and `closure_scalar`. -/
theorem lemma_15_28_core :
    type_of% @fine_anchoredUnitary ∧ type_of% @fine_transportedProjection ∧
    type_of% @fine_selfPassage_square ∧ type_of% @fine_gradeLabels ∧
    type_of% @numberedParts ∧ type_of% @fine_numberedParts_pass ∧
    type_of% @components ∧ type_of% @component_passes ∧ type_of% @closure_scalar :=
  ⟨@fine_anchoredUnitary, @fine_transportedProjection, @fine_selfPassage_square, @fine_gradeLabels,
    @numberedParts, @fine_numberedParts_pass, @components, @component_passes, @closure_scalar⟩

end SymPlGH.Paper.Section15Steps
