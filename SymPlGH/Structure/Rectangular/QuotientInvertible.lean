module

public import SymPlGH.Structure.Rectangular.RankTest
public import SymPlGH.Hardness.Ordinary.ClassFormLifted
public import SymPlGH.Problem.SymmetricToSortedDouble

@[expose] public section

attribute [local simp] Function.swap

/-!
# The quotient of a nonhard class form is invertible

Theorem 19.7 in the form used by Lemma 31.4 and Theorem 24.2: a nonhard ordinary presentation in class form has
invertible quotient.

The sorted restriction of the presentation is nonhard
(`isTuringHard_of_sortedDouble`), so `rectangularRank` gives rank equal to
the number of proportional-row classes, which is the number of classes of
the form (`ClassForm.rowClassCount_eq`). The table factors through the
quotient (`ClassForm.factor`), so the quotient has full rank.

* `det_ne_zero_of_rank_eq`: a square complex matrix of full rank is
  invertible.
* `p97`: the proposition `P97` of `ScalarTheorem`.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.Structure PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix

/-- A square matrix of full rank has nonzero determinant. -/
theorem det_ne_zero_of_rank_eq {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (h : K.rank = n) :
    K.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hKv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have top : LinearMap.range K.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Matrix.finrank_range_mulVecLin, h, Module.finrank_fin_fun])
  have inj := LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp top)
  exact hv (inj (by rw [Matrix.mulVecLin_apply, hKv, map_zero]))

/-- **Theorem 19.7**: a nonhard presentation in class form has
invertible quotient. -/
theorem p97 : P97 := by
  intro q P F notHard
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hr : F.r = 0 := by
      by_contra hr
      have h := F.card ⟨0, Nat.pos_of_ne_zero hr⟩
      rw [Fintype.card_eq_zero] at h
      exact F.size_pos.ne h
    have : IsEmpty (Fin F.r) := by rw [hr]; infer_instance
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have sortedNotHard :
      ¬ IsTuringHard (EdgeProblem.sorted P.field P.interaction.table).member.2 :=
    fun hard => notHard (isTuringHard_of_sortedDouble P hard)
  have live : ∀ i j, P.interaction.table i j ≠ 0 := fun i j h =>
    F.entry_ne_zero i j (by simp [cmat, h])
  obtain ⟨-, rank⟩ := rectangularRank P.field P.interaction.table hq hq live sortedNotHard
  have rankA : (cmat P).rank = F.r := by
    have count := F.rowClassCount_eq
    change (Matrix.of (cmat P)).rank = rowClassCount (cmat P) at rank
    exact rank.trans count
  apply det_ne_zero_of_rank_eq
  apply le_antisymm (by simpa using Matrix.rank_le_card_width F.K)
  calc F.r = (cmat P).rank := rankA.symm
    _ = (F.E * F.K * F.Eᵀ).rank := congrArg Matrix.rank F.factor
    _ ≤ F.K.rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end SymPlGH.Hardness.Ordinary
