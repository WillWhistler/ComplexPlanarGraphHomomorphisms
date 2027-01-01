module

public import SymPlGH.Paper.Section32CrossingTestPrinted

@[expose] public section

/-!
# The exact crossed test on the outer code, from the printed crossing test

`exactOCrossedTest_printed`: on a separated chart of an extremal pump of a
nonhard presentation, a nonnegative positive semidefinite class actual `Y`
satisfies the rank-one equation of its sums over the pairs of parts of the
code `E`, whose annihilator is the code `O` (Lemma 32.5, the crossing test,
with `X` the code `E`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary.Outer SymPlGH.Core SymPlGH.TwoSorted
open scoped BigOperators Matrix Classical

set_option backward.isDefEq.respectTransparency false

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

open NoPump

/-- **The exact crossed test on the outer code of a separated chart** (Lemma 32.5). -/
theorem exactOCrossedTest_printed (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X)
    (C : SeparatedChart P L X) : ExactOCrossedTest C := by
  intro Y hY nn psd i j hne
  obtain ⟨u, v, huv⟩ : ∃ u v, Y u v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    unfold physOuterAvg
    exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by simp [hall u v]
  set c : ℝ := (Y u v)⁻¹ with hc
  have cpos : 0 < c := inv_pos.mpr (lt_of_le_of_ne (nn u v) (Ne.symm huv))
  set Y' : Matrix (Fin L.order) (Fin L.order) ℝ := fun a b => c * Y a b with hY'
  have av : ExactAdjoinable L Y' := exactAdjoinable_normalised hY nn huv
  have symm : Y.IsSymm := psd.isHermitian.isSymm
  have symm' : Y'.IsSymm := by
    unfold Matrix.IsSymm
    ext a b
    rw [Matrix.transpose_apply]
    show c * Y b a = c * Y a b
    rw [symm.apply a b]
  have psd' : Y'.PosSemidef := by
    have : Y' = c • Y := by ext a b; simp [hY']
    rw [this]
    exact psd.smul cpos.le
  have nn' : ∀ a b, 0 ≤ Y' a b := fun a b => mul_nonneg cpos.le (nn a b)
  have hi : ExactAdjoinable L
      (fun u v : Fin L.order => if (eSetoid C).r u v then (1 : ℝ) else 0) := by
    convert exactAdjoinable_eInd hX C using 1
    ext a b
    simp only [eInd]
    by_cases h : eKey C a = eKey C b
    · rw [ite_eq_left (show (eSetoid C) a b from h), ite_eq_left h]
    · rw [ite_eq_right (show ¬ (eSetoid C) a b from h), ite_eq_right h]
  have key := SymPlGH.Paper.CrossingTestPrinted.rankOne_psd nh L
    (eSetoid C) C.h (C.h * C.s * 2 ^ C.e) (width_eSetoid C)
    (by rw [dual_eSetoid C]; exact width_oSetoid C)
    (by simpa only [Fintype.card_fin] using card_eq_width_mul C)
    (by rw [dual_eSetoid C]; exact eSetoid_le_oSetoid C)
    hi Y' av symm' nn' psd' (outerRep C i) (outerRep C j)
  rw [dual_eSetoid C] at key
  simp only [hY', outerSumR_smul, ← physOuterAvg_eq_outerSumR] at key
  have hc0 : c ≠ 0 := cpos.ne'
  have := key (mul_ne_zero hc0 hne)
  have e : c * c * (physOuterAvg C Y i j * physOuterAvg C Y j i) =
      c * c * (physOuterAvg C Y i i * physOuterAvg C Y j j) := by
    linear_combination this
  exact mul_left_cancel₀ (mul_ne_zero hc0 hc0) e

end SymPlGH.Hardness.Ordinary
