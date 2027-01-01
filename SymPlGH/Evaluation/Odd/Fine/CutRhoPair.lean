module

public import SymPlGH.Evaluation.Odd.Fine.RegularCutChartVec

/-!
# The matching cut of the fine host on the cut wire, from its chart in the pair of the wire
(Lemmas 15.17 and 15.16)

See Lemmas 15.17 and 15.16.

For a graded standard Frobenius algebra `C` on `X` (the fine host on its labels) and its chart `L` in the pair `S ⊗ Sᵛ`
of the cut wire `ℂ^σ`, isometric up to `c`, carrying the product to `s` times the composition and the unit to `t` times
the identity with `s t = 1`, the grades of `C` act on the cut wire by `x ↦ s L(x)`, a representation of the matching
cut of `C` with standard traces (`pairCutRepresentation`), of scale `|s|² c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Selection

variable {X G : Type} [Fintype X] [DecidableEq X] [AddCommGroup G] [Fintype G] [DecidableEq G]
  {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]

/-- **The matching cut of the fine host on the cut wire** (Lemmas 15.17 and 15.16): from the chart `L` of
the host in the pair of the cut wire. -/
def pairCutRepresentation (C : GradedFrobenius X G) (L : Matrix (σ × σ) X ℂ) (s t : ℂ) (c : ℝ)
    (hiso : Lᴴ * L = (c : ℂ) • 1)
    (hmul : ∀ a b : Matrix X Unit ℂ,
      pairVecOp (L * (frobeniusLeftAction C.m a * b)) = s • (pairVecOp (L * a) * pairVecOp (L * b)))
    (hunit : pairVecOp (L * C.η) = t • 1) (hst : s * t = 1) : CutRepresentation C.toMatchingCutAlgebra σ :=
  (WireChart.ofPair C.laws L s t c 1 (by rw [conjTranspose_one, Matrix.one_mul]) hiso hmul
    (by rw [hunit, conjTranspose_one, Matrix.one_mul]) hst).cutRepresentation C

theorem pairCutRepresentation_ρ (C : GradedFrobenius X G) (L : Matrix (σ × σ) X ℂ) (s t : ℂ) (c : ℝ)
    (hiso hmul hunit hst) (a : Matrix X Unit ℂ) :
    (pairCutRepresentation C L s t c hiso hmul hunit hst).ρ (frobeniusLeftAction C.m a) =
      s • pairVecOp (L * a) := by
  change (WireChart.ofPair C.laws L s t c 1 _ hiso hmul _ hst).rep (frobeniusLeftAction C.m a) = _
  rw [WireChart.rep_leftAction _ C.laws, WireChart.ofPair_χ, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem pairCutRepresentation_scale (C : GradedFrobenius X G) (L : Matrix (σ × σ) X ℂ) (s t : ℂ) (c : ℝ)
    (hiso hmul hunit hst) :
    (pairCutRepresentation C L s t c hiso hmul hunit hst).scale = ((starRingEnd ℂ) s * s).re * c := rfl

end SymPlGH.Evaluation.Odd.Fine
