module

public import SymPlGH.Paper.Section14StepsDiagReadout
public import SymPlGH.Paper.Section14StepsDisplacementTypeRight

@[expose] public section

attribute [local simp] Function.swap

/-!
# The diagonal of a displacement wire of the right side is a readout (Section 14.6, Lemma 14.17, law (B2))

For a displacement wire `𝕄` of the right side, with the passage of the left colour formed with the exponents
`1, 1` (in the transposed form `dispTypeR 𝕄 C (-1) (-1)`, which runs from `1` to `1`), the diagonal
`k_y(Z) = Z(y, y)` is a readout of the right side (`diag_isReadoutR`): it absorbs its own colour, and the left
colour slides, since the array of `Cᵀ` formed with the exponent `-1` is the passage `P_{zx}` of the left colour
(`Pp_transpose_neg`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWireSystem

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsOtherColour
  SymPlGH.Paper.StepsOtherPassage SymPlGH.Paper.StepsReadout
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

theorem diag_slides_e [Nonempty ι] {C : Matrix ι ι ℂ} {e : ℤ} (hE : (pw C e).IsHadamard) (N : DisplacementWire A)
    (hmem : ∀ yh y g, kap C e e yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) (yh y : ι) :
    Pp C e e yh y * Matrix.of (diagForm N) = Matrix.of (diagForm N) * compression N C e e yh y := by
  ext x g
  have e' := congrFun (kap_diag_apply hE yh y (basis N g)) x
  rw [elt_of_mem N (hmem yh y g), SymPlGH.Paper.StepsDisplacementRuns.elt_apply] at e'
  simp only [mulVec, dotProduct] at e'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.of_apply, diagForm]
  rw [← e']
  simp only [compression]
  exact Finset.sum_congr rfl fun g' _ => mul_comm _ _

/-- The array of `Cᵀ` formed with the exponent `-1` is the passage of the left colour formed with `1`. -/
theorem Pp_transpose_neg {C : Matrix ι ι ℂ} (hC : C.IsHadamard) (z x : ι) :
    Pp Cᵀ (-1) (-1) z x = SymPlGH.Paper.StepsSquareRange.Pab C 1 1 z x := by
  have inv : ∀ a b, (C a b)⁻¹ = conj (C a b) := fun a b =>
    (eq_inv_of_mul_eq_one_left (had_abs hC a b)).symm
  ext w w'
  simp only [Pp, sig, SymPlGH.Paper.StepsSquareRange.Pab, SymPlGH.Paper.StepsSquareRange.rankOne,
    SymPlGH.Paper.StepsSquareRange.rho, pw_apply, transpose_apply, _root_.zpow_neg, zpow_one, inv, Matrix.of_apply,
    Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_mul', map_mul, Complex.star_def,
    Complex.conj_conj]
  ring

/-- **The diagonal of a displacement wire of the right side is a readout of the right side.** -/
theorem diag_isReadoutR [Nonempty ι] {C : Matrix ι ι ℂ} (hC : C.IsHadamard) (hm : (pw Cᵀ (-1)).IsHadamard)
    (N : DisplacementWire A)
    (hmem : ∀ yh y g, kap Cᵀ (-1) (-1) yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) :
    IsReadoutR C (dispTypeR N C (-1) (-1)) (diagForm N) :=
  ⟨diag_absorbs N, fun z x => by rw [← Pp_transpose_neg hC]; exact diag_slides_e hm N hmem z x⟩

end SymPlGH.Paper.StepsWireSystem
