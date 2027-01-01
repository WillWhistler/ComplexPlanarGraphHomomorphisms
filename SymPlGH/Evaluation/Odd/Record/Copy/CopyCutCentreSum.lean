module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassExpands
public import SymPlGH.Evaluation.Odd.Record.PhysicalFaithful
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal

@[expose] public section

attribute [local simp] Function.swap

/-!
# The separability projection cut by a copy, from the decomposition of the centre by the copies (Lemma 15.17)

Lemma 15.17 (the centre of the vacuum is spanned by its block units), Lemma 15.17 (the cut by a
lifted block unit `p̂_i`, `Q Z Q = d_B⁻¹ (η Q)^* (η Q)`).

* `RecordDatum.centre_of_sum`: if the separability projection is `r Σ_x c_x c_x^*` for states `c_x` and the
  self-adjoint maps `Q_y` act on the states by `Q_y c_x = δ_{xy} c_y`, then `Q_y Z Q_y = r c_y c_y^*`: each term is
  `(Q_y c_x)(Q_y c_x)^*`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {w : List (Fin R.letters)}

/-- **The separability projection cut by a copy is the projection onto the copy** when it is the sum of the
projections onto the copies (`CopyCutData.c_centre`, Lemma 15.17): for states `c_x`, self-adjoint maps `Q_y`
with `Q_y c_x = δ_{xy} c_y`, and `Z = r Σ_x c_x c_x^*`, `Q_y Z Q_y = r c_y c_y^*`. -/
theorem centre_of_sum {ι : Type} [Fintype ι] [DecidableEq ι] {c : ι → R.OMap [] w} {Q : ι → R.OMap w w}
    (hQs : ∀ y, oadj laws (Q y) = Q y) (hQc : ∀ x y, ocomp laws (Q y) (c x) = if x = y then c y else 0)
    {Z : R.OMap w w} {r : L.K} (hZ : Z = r • ∑ x, ocomp laws (c x) (oadj laws (c x))) (y : ι) :
    ocomp laws (Q y) (ocomp laws Z (Q y)) = r • ocomp laws (c y) (oadj laws (c y)) := by
  have hterm : ∀ x, ocomp laws (Q y) (ocomp laws (ocomp laws (c x) (oadj laws (c x))) (Q y)) =
      if x = y then ocomp laws (c y) (oadj laws (c y)) else 0 := fun x => by
    have hadj : ocomp laws (oadj laws (c x)) (Q y) = oadj laws (ocomp laws (Q y) (c x)) := by
      rw [oadj_ocomp, hQs]
    calc ocomp laws (Q y) (ocomp laws (ocomp laws (c x) (oadj laws (c x))) (Q y))
        = ocomp laws (ocomp laws (Q y) (c x)) (ocomp laws (oadj laws (c x)) (Q y)) := by
          simp only [ocomp_assoc]
      _ = _ := by
          rw [hadj, hQc]
          split_ifs with h
          · rfl
          · rw [oadj_zero, ocomp_zero_left]
  rw [hZ, ocomp_smul_left, ocomp_smul_right, ocomp_sum_left, ocomp_sum_right]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
