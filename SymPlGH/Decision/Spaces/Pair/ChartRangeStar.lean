module

public import SymPlGH.Decision.Spaces.Pair.ChartSubalgebraStar

/-!
# The `*`-law through a chart into the middle pair at its own range (Lemma 15.17)

Lemma 15.17 (the block units act on `S` as orthogonal projections), Lemma 15.17 (the range is
adjoint-closed), Lemma 15.17.

* `unit_comp_elemRMul_chart`: for a multiplicative chart `ψ` with `E ≫ ψ = ψ`, the image of the unit fixes the range
  of `ψ` by left multiplication (the premise `hcorner` of `frobRStar_chart_of_range` at the range `ψ† ≫ ψ`);
* `elementActR_star_of_chartRange`: **the `*`-law of the image of a cut of the unit through a multiplicative chart
  into the middle pair**, with range projection `ψ† ≫ ψ`, when the coproduct of the unit of the middle pair is graded
  for the range;
* `centralCut_tensorHom_mul`, `centralCut_adjoint_mul`, `centralCut_frobenius`: a self-adjoint projection `E'` acting
  equally on both factors of a product passes it and its adjoint, and the product cut by `E'` keeps the Frobenius law;
  `elementActR_star_of_chartCut`: **the `*`-law through a chart of the central cut of the vacuum** with initial
  projection `E ≫ E'` (Section 15: `C = e F Fᵛ e`, the vacuum cut by the position of the cell);
* `elementActR_star_smul`: the `*`-law is kept by real multiples.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The image of the unit fixes the range of a multiplicative chart by left multiplication.** -/
theorem unit_comp_elemRMul_chart (d : MonoidalDagger C) {H A : C} {M : H ⊗ H ⟶ H} {U : 𝟙_ C ⟶ H} {E : H ⟶ H}
    {N : A ⊗ A ⟶ A} {ψ : H ⟶ A} (humH : (λ_ H).inv ≫ (U ▷ H) ≫ M = E) (hmul : (ψ ⊗ₘ ψ) ≫ N = M ≫ ψ)
    (hEψ : E ≫ ψ = ψ) (y : 𝟙_ C ⟶ A) (hy : y ≫ d.adjoint ψ ≫ ψ = y) :
    (U ≫ ψ) ≫ elemRMul N y = y := by
  have e : y = (y ≫ d.adjoint ψ) ≫ ψ := by rw [Category.assoc, hy]
  rw [e, Category.assoc U, comp_elemRMul_of_mul hmul, ← Category.assoc U, ← comp_elemLMul, elemLMul, humH,
    Category.assoc, hEψ]

/-- **The `*`-law of the image of a cut of the unit through a multiplicative chart into the middle
pair** (Lemma 15.17), at the range `ψ† ≫ ψ` of the chart: the Frobenius data of `H`, the
multiplicativity of `ψ`, its initial
projection `E` and the grading of the coproduct of the unit of the middle pair for the range. -/
theorem elementActR_star_of_chartRange (d : MonoidalDagger C) {H : C} {M : H ⊗ H ⟶ H} {U : 𝟙_ C ⟶ H}
    {E Q : H ⟶ H} (X Y : C) [ExactPairing X Y] {ψ : H ⟶ X ⊗ Y}
    (hfrobH : (H ◁ d.adjoint M) ≫ (α_ H H H).inv ≫ (M ▷ H) = M ≫ d.adjoint M)
    (hmuH : (ρ_ H).inv ≫ (H ◁ U) ≫ M = E) (humH : (λ_ H).inv ≫ (U ▷ H) ≫ M = E)
    (hEMH : E ≫ d.adjoint M = d.adjoint M) (hUE : U ≫ E = U) (hE : d.adjoint E = E)
    (hmul : (ψ ⊗ₘ ψ) ≫ pairMidProd X Y = M ≫ ψ) (hiso : ψ ≫ d.adjoint ψ = E) (hEψ : E ≫ ψ = ψ)
    (hcup : η_ X Y ≫ d.adjoint (pairMidProd X Y) ≫ ((X ⊗ Y) ◁ (d.adjoint ψ ≫ ψ)) =
      η_ X Y ≫ d.adjoint (pairMidProd X Y) ≫ ((d.adjoint ψ ≫ ψ) ⊗ₘ (d.adjoint ψ ≫ ψ)))
    (hQ : d.adjoint Q = Q) (hQM : (H ◁ Q) ≫ M = M ≫ Q) (hQE : Q ≫ E = Q) :
    elementActRStar d X Y ((U ≫ Q) ≫ ψ) = elementActR X Y ((U ≫ Q) ≫ ψ) := by
  have hP : d.adjoint (d.adjoint ψ ≫ ψ) = d.adjoint ψ ≫ ψ := by rw [d.adjoint_comp, d.adjoint_adjoint]
  exact elementActR_star_of_vacuumChart d X Y hfrobH hmuH humH hEMH hUE hE hmul hiso hEψ rfl hP hcup
    (fun y hy => unit_comp_elemRMul_chart d humH hmul hEψ y hy) hQ hQM hQE

section Cut

variable (d : MonoidalDagger C) {H : C} {M : H ⊗ H ⟶ H} {E' : H ⟶ H}

/-- A projection acting equally on both factors of a product passes it. -/
theorem centralCut_tensorHom_mul (hE'i : E' ≫ E' = E') (hE'L : (E' ▷ H) ≫ M = M ≫ E') (hE'R : (H ◁ E') ≫ M = M ≫ E') :
    (E' ⊗ₘ E') ≫ M = M ≫ E' := by
  rw [tensorHom_def, Category.assoc, hE'R, ← Category.assoc, hE'L, Category.assoc, hE'i]

/-- The adjoint of the product passes a self-adjoint projection acting equally on both factors. -/
theorem centralCut_adjoint_mul (hE'i : E' ≫ E' = E') (hE'a : d.adjoint E' = E') (hE'L : (E' ▷ H) ≫ M = M ≫ E')
    (hE'R : (H ◁ E') ≫ M = M ≫ E') : E' ≫ d.adjoint M = d.adjoint M ≫ (E' ⊗ₘ E') := by
  have h := congrArg d.adjoint (centralCut_tensorHom_mul hE'i hE'L hE'R)
  have ht : d.adjoint (E' ⊗ₘ E') = E' ⊗ₘ E' := by
    rw [tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, hE'a, whisker_exchange,
      ← tensorHom_def]
  rw [d.adjoint_comp, d.adjoint_comp, ht, hE'a] at h
  exact h.symm

/-- **The Frobenius law of the cut of a product by a central projection.** -/
theorem centralCut_frobenius (hfrob : (H ◁ d.adjoint M) ≫ (α_ H H H).inv ≫ (M ▷ H) = M ≫ d.adjoint M)
    (hE'i : E' ≫ E' = E') (hE'a : d.adjoint E' = E') (hE'L : (E' ▷ H) ≫ M = M ≫ E')
    (hE'R : (H ◁ E') ≫ M = M ≫ E') :
    (H ◁ d.adjoint ((E' ⊗ₘ E') ≫ M)) ≫ (α_ H H H).inv ≫ (((E' ⊗ₘ E') ≫ M) ▷ H) =
      ((E' ⊗ₘ E') ≫ M) ≫ d.adjoint ((E' ⊗ₘ E') ≫ M) := by
  have hK := centralCut_tensorHom_mul hE'i hE'L hE'R
  have hA := centralCut_adjoint_mul d hE'i hE'a hE'L hE'R
  have hadj : d.adjoint ((E' ⊗ₘ E') ≫ M) = E' ≫ d.adjoint M := by
    rw [hK, d.adjoint_comp, hE'a]
  rw [hadj, hK, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  have hT : (E' ⊗ₘ E') ≫ (E' ▷ H) = E' ⊗ₘ E' := by
    rw [tensorHom_def', Category.assoc, ← MonoidalCategory.comp_whiskerRight, hE'i]
  calc (H ◁ E') ≫ (H ◁ d.adjoint M) ≫ (α_ H H H).inv ≫ (M ▷ H) ≫ (E' ▷ H)
      = (H ◁ E') ≫ ((H ◁ d.adjoint M) ≫ (α_ H H H).inv ≫ (M ▷ H)) ≫ (E' ▷ H) := by
        simp only [Category.assoc]
    _ = M ≫ d.adjoint M ≫ (E' ⊗ₘ E') := by
        rw [hfrob, ← Category.assoc, ← Category.assoc, hE'R, Category.assoc, Category.assoc, reassoc_of% hA, hT]
    _ = M ≫ E' ≫ E' ≫ d.adjoint M := by
        rw [reassoc_of% hE'i, hA]

end Cut

/-- **The `*`-law through a chart of a central cut of the vacuum** (Section 15, `C = e F Fᵛ e`): a
chart `ψ : H → X ⊗ Y` multiplicative for the product of `H`, fixed by a central self-adjoint projection `E'` of `H`
commuting with `E` and with the block cut `Q`, with initial projection `E ≫ E'` and graded range, carries the
image of `U ≫ Q` to an element obeying the `*`-law. -/
theorem elementActR_star_of_chartCut (d : MonoidalDagger C) {H : C} {M : H ⊗ H ⟶ H} {U : 𝟙_ C ⟶ H}
    {E E' Q : H ⟶ H} (X Y : C) [ExactPairing X Y] {ψ : H ⟶ X ⊗ Y}
    (hfrobH : (H ◁ d.adjoint M) ≫ (α_ H H H).inv ≫ (M ▷ H) = M ≫ d.adjoint M)
    (hmuH : (ρ_ H).inv ≫ (H ◁ U) ≫ M = E) (humH : (λ_ H).inv ≫ (U ▷ H) ≫ M = E)
    (hEMH : E ≫ d.adjoint M = d.adjoint M) (hUE : U ≫ E = U) (hE : d.adjoint E = E)
    (hE'i : E' ≫ E' = E') (hE'a : d.adjoint E' = E') (hE'L : (E' ▷ H) ≫ M = M ≫ E')
    (hE'R : (H ◁ E') ≫ M = M ≫ E') (hE'E : E' ≫ E = E ≫ E') (hE'ψ : E' ≫ ψ = ψ)
    (hmul : (ψ ⊗ₘ ψ) ≫ pairMidProd X Y = M ≫ ψ) (hiso : ψ ≫ d.adjoint ψ = E ≫ E') (hEψ : E ≫ ψ = ψ)
    (hcup : η_ X Y ≫ d.adjoint (pairMidProd X Y) ≫ ((X ⊗ Y) ◁ (d.adjoint ψ ≫ ψ)) =
      η_ X Y ≫ d.adjoint (pairMidProd X Y) ≫ ((d.adjoint ψ ≫ ψ) ⊗ₘ (d.adjoint ψ ≫ ψ)))
    (hQ : d.adjoint Q = Q) (hQM : (H ◁ Q) ≫ M = M ≫ Q) (hQE : Q ≫ E = Q) (hQE' : Q ≫ E' = E' ≫ Q) :
    elementActRStar d X Y ((U ≫ Q) ≫ ψ) = elementActR X Y ((U ≫ Q) ≫ ψ) := by
  have hK := centralCut_tensorHom_mul hE'i hE'L hE'R
  have hA := centralCut_adjoint_mul d hE'i hE'a hE'L hE'R
  -- the cut Frobenius data
  have hmuC : (ρ_ H).inv ≫ (H ◁ (U ≫ E')) ≫ ((E' ⊗ₘ E') ≫ M) = E ≫ E' := by
    rw [hK, MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% hE'R, hE'i, ← Category.assoc,
      ← Category.assoc, Category.assoc (ρ_ H).inv, hmuH]
  have humC : (λ_ H).inv ≫ ((U ≫ E') ▷ H) ≫ ((E' ⊗ₘ E') ≫ M) = E ≫ E' := by
    rw [hK, MonoidalCategory.comp_whiskerRight, Category.assoc, reassoc_of% hE'L, hE'i,
      ← Category.assoc, ← Category.assoc, Category.assoc (λ_ H).inv, humH]
  have hadj : d.adjoint ((E' ⊗ₘ E') ≫ M) = E' ≫ d.adjoint M := by rw [hK, d.adjoint_comp, hE'a]
  have hEMC : (E ≫ E') ≫ d.adjoint ((E' ⊗ₘ E') ≫ M) = d.adjoint ((E' ⊗ₘ E') ≫ M) := by
    rw [hadj, Category.assoc, reassoc_of% hE'i, ← Category.assoc, ← hE'E, Category.assoc, hEMH]
  have hUEC : (U ≫ E') ≫ E ≫ E' = U ≫ E' := by
    rw [Category.assoc, ← Category.assoc E', hE'E, Category.assoc, hE'i, ← Category.assoc, hUE]
  have hEC : d.adjoint (E ≫ E') = E ≫ E' := by rw [d.adjoint_comp, hE, hE'a, hE'E]
  have hmulC : (ψ ⊗ₘ ψ) ≫ pairMidProd X Y = ((E' ⊗ₘ E') ≫ M) ≫ ψ := by
    rw [Category.assoc, ← hmul, ← Category.assoc, tensorHom_comp_tensorHom, hE'ψ]
  have hEψC : (E ≫ E') ≫ ψ = ψ := by rw [Category.assoc, hE'ψ, hEψ]
  have hQ' : d.adjoint (Q ≫ E') = Q ≫ E' := by rw [d.adjoint_comp, hQ, hE'a, hQE']
  have hQMC : (H ◁ (Q ≫ E')) ≫ ((E' ⊗ₘ E') ≫ M) = ((E' ⊗ₘ E') ≫ M) ≫ (Q ≫ E') := by
    rw [hK, MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% hE'R, hE'i, ← Category.assoc, hQM,
      Category.assoc, Category.assoc, ← Category.assoc E' Q E', ← hQE', Category.assoc, hE'i]
  have hQEC : (Q ≫ E') ≫ E ≫ E' = Q ≫ E' := by
    rw [Category.assoc, ← Category.assoc E', hE'E, Category.assoc, hE'i, ← Category.assoc, hQE]
  have h := elementActR_star_of_chartRange d X Y (centralCut_frobenius d hfrobH hE'i hE'a hE'L hE'R) hmuC humC hEMC hUEC
    hEC hmulC hiso hEψC hcup hQ' hQMC hQEC
  have he : ((U ≫ E') ≫ Q ≫ E') ≫ ψ = (U ≫ Q) ≫ ψ := by
    simp only [Category.assoc]
    rw [hE'ψ, ← Category.assoc E' Q ψ, ← hQE', Category.assoc, hE'ψ]
  rw [← he]
  exact h

end SymPlGH.Decision.Spaces.Pair
