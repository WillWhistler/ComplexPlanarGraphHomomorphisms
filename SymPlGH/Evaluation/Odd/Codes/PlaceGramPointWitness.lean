module

public import SymPlGH.Evaluation.Odd.Codes.GramScalarCount
public import SymPlGH.Evaluation.Odd.Codes.FrobCommLiteral

/-!
# The scalar of the Gram of an action from one point of the code (Lemma 15.17 and Section 13)

Lemma 15.17 (a point of the opened `J` acts by an orthogonal projection), Lemma 15.17 (the
local trace identity of a selected piece), Lemma 13.1 (the powers rule).

For a natural dagger action `ρ` of a code on its whole space, the vanishing combinations of the slices are an ideal
of the code (`FrobCode.PlaceAction.sum_mul`), and the inner product of the code is the counit after the product with
the star (`FrobCode.inner_eq_counit_mul_of_star`, from the snake of the cup). So a self-adjoint vector `u` spanning
its own ideal (`u · w ∈ ℂ u` for every `w`) whose action is nonzero is orthogonal to every vanishing combination and
lies on the support of the flattened slices (`FrobCode.PlaceAction.kerProj_mulVec_of_point`). With the Gram of the
slices `c` times that support, the counit form of the trace of the action of such a point fixes `c`
(`FrobCode.PlaceAction.gramScalar_eq_of_point`), and every slice has trace `c` times the conjugate of the live unit
`P₀ η` (`FrobCode.PlaceAction.trace_eq_live_of_gram`, `FrobCode.PlaceAction.trace_eq_live_of_point`). No
faithfulness of the action is used: points acting by zero are allowed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames
open scoped ComplexOrder

/-- Rotating three finite sums. -/
theorem sum_rot3' {α β γ M : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M] (f : α → β → γ → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

namespace FrobCode

variable {K : FrobCode}

/-- The product of two vectors of a code: `(u · w)_g = Σ_(a, b) m(g | a, b) u_a w_b`. -/
def vmul (K : FrobCode) (u w : K.H → ℂ) : K.H → ℂ := fun g => ∑ a, ∑ b, K.m g (a, b) * (u a * w b)

variable {Y : Type} [Fintype Y] [DecidableEq Y] {ρ : Matrix Y (K.H × Y) ℂ}

/-- **The action of a product is the product of the actions.** -/
theorem PlaceAction.sum_mul (hρ : K.PlaceAction ρ) (u w : K.H → ℂ) :
    (∑ h, u h • placeSlice ρ h) * (∑ h, w h • placeSlice ρ h) = ∑ g, K.vmul u w g • placeSlice ρ g := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, hρ.mul, Finset.smul_sum, smul_smul, vmul,
    Finset.sum_smul]
  refine (sum_rot3' _).trans ?_
  exact Finset.sum_congr rfl fun g _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by rw [mul_comm (u a * w b)])

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
