module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopySumRmul
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum

@[expose] public section

attribute [local simp] Function.swap

/-!
# The sum of the projections onto states built from adjoint right multiplications (Lemma 15.17)

See Lemma 15.17.

* `RecordDatum.sum_ocomp_oadj_of_rmulO_adj`: for states `c_x = Σ_h D_h R_{γ_x(h)}^*` (`D_h^*` left linear) with
  `Σ_x γ_x(h)^* γ_x(k) = δ_{hk}`, `Σ_x c_x c_x^* = Σ_h D_h D_h^*`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {w : List (Fin R.letters)}

/-- **The projections onto states built from adjoint right multiplications sum to those of their coefficients**:
`Σ_x c_x c_x^* = Σ_h D_h D_h^*` for `c_x = Σ_h D_h R_{γ_x(h)}^*` and `Σ_x γ_x(h)^* γ_x(k) = δ_{hk}` (the
order of the completeness that holds for every code). -/
theorem sum_ocomp_oadj_of_rmulO_adj {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (γ : ι → κ → R.Reg → L.K)
    (hγ : ∀ h k, ∑ x, R.prod (γ x k) (R.star (γ x h)) = if h = k then R.unit else 0) (D : κ → R.OMap [] w)
    (hD : ∀ h, R.LeftLinear (oadj laws (D h))) :
    ∑ x, ocomp laws (∑ h, ocomp laws (D h) (oadj laws (rmulO laws (γ x h))))
        (oadj laws (∑ h, ocomp laws (D h) (oadj laws (rmulO laws (γ x h))))) =
      ∑ h, ocomp laws (D h) (oadj laws (D h)) := by
  have hR : ∀ h k, ∑ x, ocomp laws (oadj laws (rmulO laws (γ x h))) (rmulO laws (γ x k)) =
      if h = k then oid laws [] else 0 := fun h k => by
    simp only [oadj_rmulO, ocomp_rmulO]
    rw [← rmulO_sum, hγ]
    split_ifs
    · exact rmulO_unit (laws := laws)
    · exact rmulO_zero (laws := laws)
  have hx : ∀ x, ocomp laws (∑ h, ocomp laws (D h) (oadj laws (rmulO laws (γ x h))))
      (oadj laws (∑ h, ocomp laws (D h) (oadj laws (rmulO laws (γ x h))))) =
      ∑ h, ∑ k, ocomp laws (D h) (ocomp laws (ocomp laws (oadj laws (rmulO laws (γ x h))) (rmulO laws (γ x k)))
        (oadj laws (D k))) := fun x => by
    rw [oadj_finset_sum, ocomp_sum_left]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ocomp_sum_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [oadj_ocomp, oadj_oadj laws (rmulO laws (γ x k)) (R.leftLinear_leftExtend laws _)]
    simp only [ocomp_assoc]
  simp only [hx]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  have hk : ∀ k, ∑ x, ocomp laws (D h) (ocomp laws (ocomp laws (oadj laws (rmulO laws (γ x h)))
      (rmulO laws (γ x k))) (oadj laws (D k))) =
      if h = k then ocomp laws (D h) (oadj laws (D h)) else 0 := fun k => by
    rw [← ocomp_sum_right, ← ocomp_sum_left, hR h k]
    split_ifs with hhk
    · subst hhk
      rw [ocomp_oid_left laws _ (hD h)]
    · rw [ocomp_zero_left, ocomp_zero_right]
  simp only [hk, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
