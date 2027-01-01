module

public import SymPlGH.Evaluation.Odd.Selection.PinChartWeights

/-!
# A matching cut read on one sheet of a pad, and its span as a commutant by dimension (Lemma 15.17)

See Lemma 15.17.

* `CutRepresentation.restrict`: a cut representation `ρ` on `ℂ^κ` read on the range of an isometry `J`, when the
  range projection `J Jᴴ` commutes with the represented grades and the traces split, `Tr(Jᴴ ρ(x) J) = c Tr ρ(x)`, is a
  cut representation `x ↦ Jᴴ ρ(x) J` of scale `c s`;
* `transport_C_iff_rightComm`: if every represented grade commutes with a right action `R` of the reference and the
  span of the represented grades is at least as large as the commutant of `R`, the span is the commutant (the premise
  `hC` of `trace_sq_transport_of_chart_pins`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix MulOpposite

namespace CutRepresentation

variable {A : MatchingCutAlgebra} {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
  (R : CutRepresentation A κ) (J : Matrix κ κ' ℂ) (hJ : Jᴴ * J = 1)
  (hE : ∀ {g : A.G} {x : Matrix A.ι A.ι ℂ}, x ∈ A.part g → J * Jᴴ * R.ρ x = R.ρ x * (J * Jᴴ))
  {c : ℝ} (hc : 0 < c) (htr : ∀ {g : A.G} {x : Matrix A.ι A.ι ℂ}, x ∈ A.part g →
    (Jᴴ * R.ρ x * J).trace = (c : ℂ) * (R.ρ x).trace)

/-- The compression `x ↦ Jᴴ x J`, as a linear map. -/
def sheetCompress : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ' κ' ℂ where
  toFun x := Jᴴ * x * J
  map_add' x y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t x := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

include hJ hE hc htr in
/-- **A cut representation read on one sheet**: the compression by an isometry whose range projection commutes with
the represented grades, with split traces. -/
def restrict : CutRepresentation A κ' where
  ρ := (sheetCompress J).comp R.ρ
  map_one := by
    change Jᴴ * R.ρ 1 * J = 1
    rw [R.map_one, Matrix.mul_one, hJ]
  map_mul := by
    intro g h x y hx _
    change Jᴴ * R.ρ (x * y) * J = Jᴴ * R.ρ x * J * (Jᴴ * R.ρ y * J)
    rw [R.map_mul (by assumption) (by assumption)]
    have e : Jᴴ * R.ρ x * J * (Jᴴ * R.ρ y * J) = Jᴴ * (J * Jᴴ * R.ρ x) * R.ρ y * J := by
      rw [hE hx]; simp only [Matrix.mul_assoc]
    rw [e, ← Matrix.mul_assoc Jᴴ (J * Jᴴ), ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  map_star := by
    intro g x hx
    change Jᴴ * R.ρ xᴴ * J = (Jᴴ * R.ρ x * J)ᴴ
    rw [R.map_star hx, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  scale := c * R.scale
  scale_pos := mul_pos hc R.scale_pos
  trace := by
    intro g x hx
    change (Jᴴ * R.ρ x * J).trace = ((c * R.scale : ℝ) : ℂ) * x.trace
    rw [htr hx, R.trace hx, Complex.ofReal_mul, mul_assoc]

theorem restrict_ρ (x : Matrix A.ι A.ι ℂ) : (R.restrict J hJ hE hc htr).ρ x = Jᴴ * R.ρ x * J := rfl

theorem restrict_scale : (R.restrict J hJ hE hc htr).scale = c * R.scale := rfl

end CutRepresentation

namespace MatchingCutAlgebra

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {A : MatchingCutAlgebra} {κ : Type} [Fintype κ]
  [DecidableEq κ] (ρ : CutRepresentation A κ) (R : Kᵐᵒᵖ →ₐ[ℂ] Matrix κ κ ℂ)

/-- **The span of the represented grades is the commutant of a right action**, when every represented grade commutes
with the action and the span has at least the dimension of the commutant. -/
theorem transport_C_iff_rightComm (hle : ∀ (g : A.G) (x : Matrix A.ι A.ι ℂ), x ∈ A.part g → ρ.ρ x ∈ rightComm R)
    (hd : Module.finrank ℂ (rightComm R) ≤ Module.finrank ℂ (A.transport ρ).C) (y : Matrix κ κ ℂ) :
    y ∈ (A.transport ρ).C ↔ y ∈ rightComm R := by
  have hC : (A.transport ρ).C ≤ rightComm R := by
    refine iSup_le fun g => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hle g x hx
  rw [Submodule.eq_of_le_of_finrank_le hC hd]

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
