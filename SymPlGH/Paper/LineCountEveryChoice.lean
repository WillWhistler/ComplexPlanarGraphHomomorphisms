module

public import SymPlGH.FiniteType.SortedCriterion

/-!
# A count of lines at the full period of every choice (Corollary 7.12)

A choice `(H, θ)` for a twinned Hadamard matrix is a periodic lift of its matrix read in `ℂ`
(`OrdinaryLift` in the nonbipartite kind, `PeriodicLift` in the bipartite kind), and its full
period `N` is `PeriodicLift.period`. By default this is twice the product of the orders of all
the phases and all the entries of the Hadamard factor. The number field `K` contains the entries, and `u` is the
number of its roots of unity.

Corollary 7.12: if the matrix has finite type, then for every choice, with `N` its full period,
for every `n` and every choice of the sides of `n` distinct terminals, the values of the gadgets
with such terminals lie on at most `N^n (1 + (2^{q²} (1+u)^{q²})^{Nn})^{q^{2Nn}}` lines, where `q`
is the number of colours, of left colours in the bipartite kind. The two plane constructions of
the proof of Theorem 7.1 hold at the full period of every lift (`ordinaryEncoding_of_lift`,
`ordinaryReadings_of_lift`, `sortedEncoding_of_lift`, `sortedReadings_of_lift`), and finite type
gives exact flatness at every degree (`ordinaryExactFlat_of_frt`, `sortedExactFlat_of_frt`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open SymPlGH.Assembly

/-- The bound of Corollary 7.12 is the word bound at `N n` legs. -/
theorem lineCount_eq_wordBound (N n q u : ℕ) :
    N ^ n * (1 + (2 ^ (q ^ 2) * (1 + u) ^ (q ^ 2)) ^ (N * n)) ^ (q ^ (2 * (N * n))) =
      N ^ n * wordBound q u (N * n) := by
  rw [wordBound, ← pow_mul, Nat.mul_comm (N * n) 2]

/-- **Corollary 7.12, nonbipartite kind.** If the symmetric matrix `M` over the number field `K`
has finite type, then for every choice `L` of `(H, θ)`, with `N = L.period` its full period, and
every `n`, the values of the gadgets with `n` distinct terminals lie on finitely many lines, at
most `N^n (1 + (2^{q²} (1+u)^{q²})^{Nn})^{q^{2Nn}}` of them, `q` the number of colours and `u` the
number of roots of unity of `K`. -/
theorem ordinary_lineCount_of_lift {q : ℕ} {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : Matrix (Fin q) (Fin q) K} (L : OrdinaryLift fun x y => ι (M x y)) (frt : OrdinaryFRT M)
    (n : ℕ) :
    (SymPlGH.projectiveRay K '' ordinaryMarkedTensors M n).Finite ∧
      (SymPlGH.projectiveRay K '' ordinaryMarkedTensors M n).ncard ≤
        L.period ^ n * (1 + (2 ^ (q ^ 2) *
          (1 + ({z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1} : Set K).ncard) ^ (q ^ 2)) ^
            (L.period * n)) ^ (q ^ (2 * (L.period * n))) := by
  have : Nonempty (Fin q) := ⟨⟨0, L.toPeriodicLift.rows_pos⟩⟩
  have flat := ordinaryExactFlat_of_frt M L.period (ordinary_powers M L.period) frt
  have key := ordinaryFRT_of_exactFlat M L.period ι (ordinaryEncoding_of_lift L)
    (ordinaryReadings_of_lift L) flat
  refine ⟨(ordinaryFRT_iff_distinct M).mp frt n, ?_⟩
  rw [lineCount_eq_wordBound]
  simpa only [Fintype.card_fin] using key.2 n

/-- **Corollary 7.12, bipartite kind.** If the bipartite block `B` over the number field `K` has
finite type, then for every choice `L` of `(H, θ)`, with `N = L.period` its full period, every
`n` and every choice `word` of the sides of `n` distinct terminals, the values of the gadgets with
such terminals lie on finitely many lines, at most
`N^n (1 + (2^{q²} (1+u)^{q²})^{Nn})^{q^{2Nn}}` of them, `q = l` the number of left colours and `u`
the number of roots of unity of `K`. -/
theorem sorted_lineCount_of_lift {l r : ℕ} {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {B : Fin l → Fin r → K} (L : PeriodicLift fun x y => ι (B x y)) (frt : SortedFRT (Matrix.of B))
    (n : ℕ) (word : Fin n → Fin 2) :
    (SymPlGH.projectiveRay K '' sortedMarkedTensors (Matrix.of B) word).Finite ∧
      (SymPlGH.projectiveRay K '' sortedMarkedTensors (Matrix.of B) word).ncard ≤
        L.period ^ n * (1 + (2 ^ (l ^ 2) *
          (1 + ({z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1} : Set K).ncard) ^ (l ^ 2)) ^
            (L.period * n)) ^ (l ^ (2 * (L.period * n))) := by
  have : Nonempty (Fin l) := ⟨⟨0, L.rows_pos⟩⟩
  have flat := sortedExactFlat_of_frt (Matrix.of B) L.period (sorted_powers (Matrix.of B) L.period)
    frt
  have key := sortedFRT_of_exactFlat (Matrix.of B) L.period ι (sortedEncoding_of_lift L)
    (sortedReadings_of_lift L) flat
  refine ⟨(sortedFRT_iff_distinct (Matrix.of B)).mp frt n word, ?_⟩
  rw [lineCount_eq_wordBound]
  simpa only [Fintype.card_fin] using key.2 n word

end SymPlGH.FiniteType
