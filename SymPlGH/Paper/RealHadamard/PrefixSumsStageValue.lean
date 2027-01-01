module

public import SymPlGH.Paper.RealHadamard.PrefixSumsStageFormula

/-!
# The prefix sums of the transfer, stage by stage

For Lemma 49.4: the four stages. The prefix sum at a node of the reading tree of the recoded
colourings is, by the length of the node, the closed form of the word stage, of the label stage or
of the index stage (`prefixValue_eq_stageValue`). Every closed form is a product of factors
computed from the input and the node.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.Witnesses SymPlGH.Paper.Example
open scoped BigOperators

variable {F : ExactFieldPresentation} {l r l' r' e q m n : ℕ} {A : Fin l → Fin r → F.K}
  {D : TwinPhaseCompletionData F l' r' q q} (S : SortedLiftData F A D e)
  {row column : Fin q ≃ Fin m × Fin n} {H : Matrix (Fin n) (Fin n) ℤ}
  (SP : ScalarSplit D row column H) (hH : IsRealHadamard H) (g : PlaneInput)

open Classical in
/-- The value of the label stage: zero in the zero case or at invalid label digits, and otherwise
the sum over the classes of the vertex being read compatible with the digits read of the terms of
the label stage. -/
def labelValue (c₀ : Fin q) (u : List Bool) : F.K :=
  if ZeroCase g D then 0 else
    if LabelsValid (q + 1) q (labelDigits (e := e) g u) then
      ∑ d : Fin q,
        if (digits (q + 1) d.val).take ((labelDigits (e := e) g u).length % (q + 1)) =
            (labelDigits (e := e) g u).drop ((labelDigits (e := e) g u).length / (q + 1) * (q + 1)) then
          labelTerm S SP hH g (row := row) (column := column) c₀ u d
        else 0
    else 0

open Classical in
/-- **The prefix sum by stages**: the word stage up to `e N` bits, the label stage while a label
is being read, the index stage afterwards. -/
def stageValue (c₀ : Fin q) (u : List Bool) : F.K :=
  if u.length ≤ e * (g.val.leftVertices + g.val.rightVertices) then
    (if ZeroCase g D then 0 else wordValue S SP hH g (row := row) c₀ u)
  else if (labelDigits (e := e) g u).length / (q + 1) < g.val.leftVertices + g.val.rightVertices then
    labelValue S SP hH g (row := row) (column := column) c₀ u
  else indexValue S g (e := e) c₀ u

/-- **The prefix sums of the transfer are the stage values** (for Lemma 49.4, the four
stages), at every node of depth at most the length of the recoded words, when odd degrees have
vanishing zero-word moments. -/
theorem prefixValue_eq_stageValue (c₀ : Fin q)
    (hodd : ∀ d, Odd d → ∀ c, zeroMoment D.leftClass D.leftPhase c d = 0 ∧
      zeroMoment D.rightClass D.rightPhase c d = 0)
    (u : List Bool) (hu : u.length ≤ e * (g.val.leftVertices + g.val.rightVertices) +
      (g.val.leftVertices + g.val.rightVertices) * (q + 1) +
        (g.val.leftVertices + g.val.rightVertices) * (l + r + 1)) :
    prefixValue g S.left S.right A (orderW g) (orderC g) u =
      stageValue S SP hH g (row := row) (column := column) c₀ u := by
  unfold stageValue
  by_cases h1 : u.length ≤ e * (g.val.leftVertices + g.val.rightVertices)
  · rw [ite_eq_left h1]
    exact prefixValue_word_eq S SP hH g c₀ hodd u h1
  rw [ite_eq_right h1]
  by_cases h2 : (labelDigits (e := e) g u).length / (q + 1) < g.val.leftVertices + g.val.rightVertices
  · rw [ite_eq_left h2, prefixValue_label_eq S SP hH g c₀ hodd u (by omega) h2]
    unfold labelValue
    by_cases hz : ZeroCase g D
    · rw [ite_eq_left hz]
      by_cases hv : LabelsValid (q + 1) q (labelDigits (e := e) g u)
      · rw [ite_eq_left hv]
        refine Finset.sum_eq_zero fun d _ => ?_
        by_cases hQ : (digits (q + 1) d.val).take ((labelDigits (e := e) g u).length % (q + 1)) =
            (labelDigits (e := e) g u).drop ((labelDigits (e := e) g u).length / (q + 1) * (q + 1))
        · rw [ite_eq_left hQ, ite_eq_left hz]
        · rw [ite_eq_right hQ]
      · rw [ite_eq_right hv]
    · rw [ite_eq_right hz]
      refine ite_congr_iff Iff.rfl (fun _ => Finset.sum_congr rfl fun d _ => ?_) (fun _ => rfl)
      exact ite_congr_iff Iff.rfl (fun _ => ite_eq_right hz) (fun _ => rfl)
  · rw [ite_eq_right h2]
    have hl : (labelDigits (e := e) g u).length = u.length - e * (g.val.leftVertices + g.val.rightVertices) :=
      List.length_drop
    have h3 : (g.val.leftVertices + g.val.rightVertices) * (q + 1) ≤ (labelDigits (e := e) g u).length := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < q + 1)).1 (not_lt.mp h2)
      linarith
    exact prefixValue_index_eq S g c₀ u (by omega) hu

end SymPlGH.Paper.RealHadamard
