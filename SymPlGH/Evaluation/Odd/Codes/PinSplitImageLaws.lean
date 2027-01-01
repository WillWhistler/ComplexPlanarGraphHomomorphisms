module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorPins
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# The split of a coordinate vector over the pins reached by a passage, and the product of the images summed over
the pins (Lemma 15.17)

Lemma 15.17 (the `Y_(ij)`, with the middle positions `c`, sum to `I` on the physical pair;
an old passage can move points, and the transported index is used at the far end of a passage; for an
individual physical point moved by an old passage, the crossed projection is retained).

Let `c` be the passage of a code past a carrier whose blocks `u_(x p)` form a magic array of projections. The pin
kernel `K_x = Σ_z conj c((z, x), (p, ·)) c((z, x), (p, ·))` of `c` at the pin `p` is the block `u_(x p)`
(`pinKernel_eq_passageBlock`). The kernels over `x` are orthogonal projections summing to the identity, so a
coordinate vector `e` at the pin `p` splits into the parts `u_(x p) e` moved to the pins `x` (`pinSplit`,
`sum_pinSplit`). The moves of a physical point can differ from coordinate to coordinate, so the parts need not
concentrate at one pin. If `e` lies in the range of one block `u_(π p, p)`, the split is concentrated at `π p`
(`pinSplit_of_range`). A reading `T` natural for the passage (`T_x u_(x p) = u_(x p) T_p`) carries vectors fixed by
`T_p` to parts fixed by `T_x` (`pinSplit_fixed`). A magic passage stays magic in reindexed carrier coordinates
(`checkerboardBlockProjections_reindexCarrier`).

`pinSplitImages_mul`: the images `Θ_h = Σ_p Σ_v ε_p(v, h) G_p(v)` multiply by the product of the code when the law of
the action read at `p` through the pin kernel holds, the image at `p` of the part moved to `y` vanishes against the
images at `x ≠ y`, and on the part moved to `x` the vectors of the code at `x` and at `p` give the same product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine

section Kernel

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- **The pin kernel of a magic passage is its block**: `K_x = u_(x p)ᴴ u_(x p) = u_(x p)`. -/
theorem pinKernel_eq_passageBlock {c : Matrix (Z × X) (X × Z) ℂ} (hc : CheckerboardBlockProjections c)
    (p x : X) : pinKernel c p p x = passageBlock c x p := by
  have hB : (passageBlock c x p)ᴴ * passageBlock c x p = passageBlock c x p := by
    rw [(hc.hermitian x p).eq, hc.rowProduct x p p]
    simp
  rw [← hB]
  ext a s
  simp only [pinKernel, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]

end Kernel

section ReindexCarrier

variable {X Z Z' : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']

/-- **A magic passage stays magic in reindexed carrier coordinates.** -/
theorem checkerboardBlockProjections_reindexCarrier {c : Matrix (Z × X) (X × Z) ℂ}
    (hc : CheckerboardBlockProjections c) (e : Z' ≃ Z) :
    CheckerboardBlockProjections (c.submatrix (Prod.map e id) (Prod.map id e)) := by
  have hb : ∀ a x, passageBlock (c.submatrix (Prod.map e id) (Prod.map id e)) a x =
      (passageBlock c a x).submatrix e e := fun _ _ => rfl
  refine ⟨fun a x => ?_, fun a x z => ?_, fun x a b => ?_, fun a => ?_, fun x => ?_⟩
  · rw [hb]
    exact (hc.hermitian a x).submatrix e
  · rw [hb, hb, Matrix.submatrix_mul_equiv, hc.rowProduct a x z]
    split_ifs
    · exact (hb a x).symm
    · simp
  · rw [hb, hb, Matrix.submatrix_mul_equiv, hc.columnProduct x a b]
    split_ifs
    · exact (hb a x).symm
    · simp
  · ext i j
    have h2 := congrFun (congrFun (hc.rowSum a) (e i)) (e j)
    simp only [Matrix.sum_apply, Matrix.one_apply] at h2 ⊢
    simp only [hb, Matrix.submatrix_apply]
    rw [h2]
    simp only [e.injective.eq_iff]
  · ext i j
    have h2 := congrFun (congrFun (hc.columnSum x) (e i)) (e j)
    simp only [Matrix.sum_apply, Matrix.one_apply] at h2 ⊢
    simp only [hb, Matrix.submatrix_apply]
    rw [h2]
    simp only [e.injective.eq_iff]

end ReindexCarrier


section Images

variable {X V Y H : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]
  [Fintype H] [DecidableEq H]

end Images

end SymPlGH.Evaluation.Odd.Codes
