module

public import SymPlGH.Paper.Section46WeightedC8

/-!
# Weighted C₈ obstruction with unnormalized row traces

Each letter contributes nine steps on one row and eight on every other
row. The sum of all the row lengths is therefore `(8 * k + 1) * w.length`.
Scaling each letter matrix by a single scalar gives the normalized theorem.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix
open scoped Kronecker

/-- The product of the traces of the original matrix around the rows. -/
def rawRowTarget {k : ℕ} (w : List (Fin k)) : ℂ :=
  ∏ a, (c8Complex ^ (8 * w.length + w.count a)).trace

theorem smul_mem_matchgateClass {l : ℕ} (z : ℂ) {A : Transfer l}
    (hA : A ∈ matchgateClass l) : z • A ∈ matchgateClass l := by
  obtain ⟨hp, hΛ⟩ := hA
  constructor
  · unfold HasParity
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rcases hp with hp | hp
    · exact Or.inl (by rw [hp])
    · exact Or.inr (by rw [hp, smul_neg])
  · rw [smul_kronecker, kronecker_smul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hΛ]

private lemma prod_scaled_letters {k l : ℕ} (z : ℂ) (A : Fin k → Transfer l)
    (w : List (Fin k)) :
    (w.map (fun i => z • A i)).prod = z ^ w.length • (w.map A).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ih, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, List.length_cons, pow_succ', List.map_cons, List.prod_cons]

private lemma sum_row_lengths {k : ℕ} (w : List (Fin k)) :
    (∑ a, (8 * w.length + w.count a)) = (8 * k + 1) * w.length := by
  have hc : (∑ a, w.count a) = w.length := by
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ w.toFinset) ?_).symm
      (List.sum_toFinset_count_eq_length w)
    intro a _ ha
    exact List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr ha)
  rw [Finset.sum_add_distrib, Finset.sum_const, hc, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

theorem rowTarget_eq_scaled_raw {k : ℕ} (w : List (Fin k)) :
    rowTarget w = ((Real.sqrt 8 : ℂ)⁻¹ ^ (8 * k + 1)) ^ w.length * rawRowTarget w := by
  have hrow (a : Fin k) : c8Row (w.count a) =
      (Real.sqrt 8 : ℂ)⁻¹ ^ (8 * w.length + w.count a) *
        (c8Complex ^ (8 * w.length + w.count a)).trace := by
    calc
      _ = c8Row (8 * w.length + w.count a) := by
        rw [c8Row, c8Row, pow_add, pow_mul, c8_normalized_pow_eight, one_pow, one_mul]
      _ = _ := by rw [c8Row, smul_pow, trace_smul, smul_eq_mul]
  unfold rowTarget rawRowTarget
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_row_lengths, pow_mul]

/-- For any fixed weighted combination of matchgate transfers there is a
nonempty word whose unnormalized row product differs from that combination. -/
theorem no_weighted_c8_raw {h k : ℕ} (hk : 2 * 8^h < k)
    (c : Fin h → ℂ) (l : Fin h → ℕ)
    (A : ∀ g, Fin k → Transfer (l g)) (hA : ∀ g i, A g i ∈ matchgateClass (l g)) :
    ∃ w : List (Fin k), w ≠ [] ∧ (∑ g, c g * (w.map (A g)).prod.trace) ≠ rawRowTarget w := by
  let z := (Real.sqrt 8 : ℂ)⁻¹ ^ (8 * k + 1)
  obtain ⟨w, hw, hne⟩ := no_weighted_c8_transfers hk c l (fun g i => z • A g i)
    (fun g i => smul_mem_matchgateClass z (hA g i))
  refine ⟨w, hw, fun he => hne ?_⟩
  rw [rowTarget_eq_scaled_raw, ← he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [prod_scaled_letters, trace_smul, smul_eq_mul, mul_left_comm]

end SymPlGH.Paper.MatchgateCycles.Weighted
