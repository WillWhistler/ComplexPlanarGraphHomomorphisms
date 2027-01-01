module

public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedCenterGrowth
public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedEntryGrowth

/-!
# Center bounds along guarded physical cut sequences

The positive-definite shape controls the displacement of each cut
center. Together with the shape-entry recurrence, this gives the
same `5^k` absolute bound for center and shape after `k` cuts.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

/-- If the starting center and shape entries are bounded by the
current `5^k` scale, every finite guarded sequence preserves the
corresponding bound at its final cut count. -/
theorem rationalEllipsoidGuardedTypedFold_center_abs_le
    {n : ℕ}
    (state : RationalEllipsoidTypedState n)
    (completed : List Unit)
    (normals : List (Fin n → ℚ))
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (state.2 row column : ℝ)))
    (hmargin : ∀ vector : Fin n → ℝ,
      (1 / (6 : ℝ) ^ completed.length) *
          (∑ index : Fin n,
            vector index ^ 2) ≤
        star vector ⬝ᵥ
          ((fun row column : Fin n =>
            (state.2 row column : ℝ)) *ᵥ vector))
    (hentry : ∀ row column : Fin n,
      |(state.2 row column : ℝ)| ≤
        (5 : ℝ) ^ completed.length)
    (hcenter : ∀ index : Fin n,
      |(state.1 index : ℝ)| ≤
        (5 : ℝ) ^ completed.length)
    (hnormals : ∀ normal ∈ normals,
      ∃ index : Fin n, normal index ≠ 0) :
    let result :=
      rationalEllipsoidGuardedTypedFold
        state completed normals
    ∀ index : Fin n,
      |(result.1 index : ℝ)| ≤
        (5 : ℝ) ^
          (completed.length + normals.length) := by
  induction normals generalizing state completed with
  | nil =>
      simpa [rationalEllipsoidGuardedTypedFold]
        using hcenter
  | cons normal rest induction =>
      have hnormal :
          ∃ index : Fin n, normal index ≠ 0 :=
        hnormals normal (by simp)
      have hrest :
          ∀ candidate ∈ rest,
            ∃ index : Fin n, candidate index ≠ 0 := by
        intro candidate hcandidate
        exact hnormals candidate (by simp [hcandidate])
      let next :=
        rationalEllipsoidGuardedTypedStep
          state normal completed
      have hstep :=
        rationalEllipsoidGuardedTypedStep_shape_invariant
          state normal completed
          hn hshape hnormal hmargin
      have hnextMargin :
          ∀ vector : Fin n → ℝ,
            (1 / (6 : ℝ) ^
                (completed ++ [()]).length) *
                (∑ index : Fin n,
                  vector index ^ 2) ≤
              star vector ⬝ᵥ
                ((fun row column : Fin n =>
                  (next.2 row column : ℝ)) *ᵥ
                  vector) := by
        simpa only [next, List.length_append,
          List.length_singleton, Nat.add_comm]
          using hstep.2
      have hnextEntry :
          ∀ row column : Fin n,
            |(next.2 row column : ℝ)| ≤
              (5 : ℝ) ^
                (completed ++ [()]).length := by
        intro row column
        have hbound :=
          rationalEllipsoidGuardedStepProgram_shape_entry_abs_le_five
            state.1 state.2 normal completed
            hn hshape hnormal
            ((5 : ℝ) ^ completed.length)
            (one_le_pow₀ (by norm_num))
            hentry row column
        simpa only [next,
          rationalEllipsoidGuardedTypedStep,
          List.length_append,
          List.length_singleton, pow_succ,
          mul_comm] using hbound
      have hnextCenter :
          ∀ index : Fin n,
            |(next.1 index : ℝ)| ≤
              (5 : ℝ) ^
                (completed ++ [()]).length := by
        intro index
        have hbound :=
          rationalEllipsoidGuardedStepProgram_center_entry_abs_le
            state.1 state.2 normal completed
            hshape hnormal
            ((5 : ℝ) ^ completed.length)
            (one_le_pow₀ (by norm_num))
            hentry index
        have hcurrent := hcenter index
        have hscale :
            (1 : ℝ) ≤ 5 ^ completed.length :=
          one_le_pow₀ (by norm_num)
        simpa only [next,
          rationalEllipsoidGuardedTypedStep,
          List.length_append,
          List.length_singleton, pow_succ] using
          (show
            |(next.1 index : ℝ)| ≤
              (5 : ℝ) ^ completed.length * 5 by
            dsimp only [next,
              rationalEllipsoidGuardedTypedStep]
            nlinarith)
      have htail :=
        induction next (completed ++ [()])
          hstep.1 hnextMargin hnextEntry
          hnextCenter hrest
      simpa only [rationalEllipsoidGuardedTypedFold,
        List.length_cons, List.length_append,
        List.length_singleton, List.length_nil,
        zero_add, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm]
        using htail

/-- From a zero center and identity shape, every printed center
coordinate is bounded by `5^k` after `k` guarded cuts. -/
theorem rationalEllipsoidGuardedTypedFold_identity_center_abs_le
    (n : ℕ)
    (normals : List (Fin n → ℚ))
    (hn : 2 ≤ n)
    (hnormals : ∀ normal ∈ normals,
      ∃ index : Fin n, normal index ≠ 0) :
    let initial : RationalEllipsoidTypedState n :=
      (fun _ => 0, 1)
    let result :=
      rationalEllipsoidGuardedTypedFold
        initial [] normals
    ∀ index : Fin n,
      |(result.1 index : ℝ)| ≤
        (5 : ℝ) ^ normals.length := by
  let initial : RationalEllipsoidTypedState n :=
    (fun _ => 0, 1)
  have hinitial :=
    rationalEllipsoidGuardedTypedFold_identity_shape
      n [] hn (by simp)
  dsimp only at hinitial
  simp only [rationalEllipsoidGuardedTypedFold,
    List.length_nil, pow_zero] at hinitial
  have hentry :
      ∀ row column : Fin n,
        |(initial.2 row column : ℝ)| ≤
          (5 : ℝ) ^ ([] : List Unit).length := by
    intro row column
    by_cases h : row = column
    · subst column
      simp [initial]
    · simp [initial, h]
  have hcenter :
      ∀ index : Fin n,
        |(initial.1 index : ℝ)| ≤
          (5 : ℝ) ^ ([] : List Unit).length := by
    intro index
    simp [initial]
  have hfold :=
    rationalEllipsoidGuardedTypedFold_center_abs_le
      initial [] normals hn
      hinitial.1
      (by simpa only [List.length_nil, pow_zero,
        one_mul] using hinitial.2)
      hentry hcenter hnormals
  simpa only [List.length_nil, zero_add]
    using hfold

end SymPlGH.Bridge
