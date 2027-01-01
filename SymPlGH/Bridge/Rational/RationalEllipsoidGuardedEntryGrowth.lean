module

public import SymPlGH.Bridge.Rational.RationalEllipsoidCentralStepEntryGrowth
public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedFoldInvariant

/-!
# Entry growth along guarded cut sequences

Every printed cut multiplies an input shape-entry bound by at most
five. Starting from the identity shape therefore gives a bound of
`5^k` after `k` supplied cuts.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

/-- The guarded physical step inherits the central-cut entry bound. -/
theorem rationalEllipsoidGuardedStepProgram_shape_entry_abs_le_five
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (completed : List Unit)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (M : ℝ) (hM : 1 ≤ M)
    (hentry : ∀ row column : Fin n,
      |(shape row column : ℝ)| ≤ M)
    (row column : Fin n) :
    let printed : ℝ :=
      (((rationalEllipsoidGuardedStepProgram.run
        ((List.ofFn center,
            List.ofFn fun i : Fin n =>
              List.ofFn (shape i)),
          (List.ofFn normal,
            completed))).2[row.val]!)[column.val]! : ℚ)
    |printed| ≤ 5 * M := by
  rw [rationalEllipsoidGuardedStepProgram_run]
  exact rationalEllipsoidCentralStepProgram_shape_entry_abs_le_five
    center shape normal
    (rationalSqrtContainmentPrecisionProgram.run
      (rationalQuadraticFormProgram.run
        (List.ofFn fun row : Fin n =>
          List.ofFn (shape row),
          List.ofFn normal)))
    (rationalEllipsoidDeterminantPrecisionProgram.run
      (List.ofFn center, completed))
    hn hshape hnormal M hM hentry row column

/-- If the input shape has entry bound `M ≥ 1`, then `k` printed
guarded cuts have entry bound `5^k · M`. -/
theorem rationalEllipsoidGuardedTypedFold_entry_abs_le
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
    (hnormals : ∀ normal ∈ normals,
      ∃ index : Fin n, normal index ≠ 0)
    (M : ℝ) (hM : 1 ≤ M)
    (hentry : ∀ row column : Fin n,
      |(state.2 row column : ℝ)| ≤ M) :
    let result :=
      rationalEllipsoidGuardedTypedFold
        state completed normals
    ∀ row column : Fin n,
      |(result.2 row column : ℝ)| ≤
        (5 : ℝ) ^ normals.length * M := by
  induction normals generalizing state completed M with
  | nil =>
      simpa [rationalEllipsoidGuardedTypedFold]
        using hentry
  | cons normal rest induction =>
      have hnormal :
          ∃ index : Fin n, normal index ≠ 0 :=
        hnormals normal (by simp)
      have hrest :
          ∀ candidate ∈ rest,
            ∃ index : Fin n, candidate index ≠ 0 := by
        intro candidate hcandidate
        exact hnormals candidate
          (by simp [hcandidate])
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
              5 * M := by
        intro row column
        simpa only [next,
          rationalEllipsoidGuardedTypedStep]
          using
            rationalEllipsoidGuardedStepProgram_shape_entry_abs_le_five
              state.1 state.2 normal completed
              hn hshape hnormal M hM hentry
              row column
      have hnextM : 1 ≤ 5 * M := by
        nlinarith
      have htail :=
        induction next (completed ++ [()])
          hstep.1 hnextMargin hrest
          (5 * M) hnextM hnextEntry
      dsimp only
      intro row column
      have htailEntry := htail row column
      simpa only [rationalEllipsoidGuardedTypedFold,
        List.length_cons, pow_succ,
        mul_assoc, mul_left_comm, mul_comm]
        using htailEntry

/-- From an identity shape, the physical shape after `k` guarded cuts
has every entry bounded by `5^k`. -/
theorem rationalEllipsoidGuardedTypedFold_identity_entry_abs_le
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
    ∀ row column : Fin n,
      |(result.2 row column : ℝ)| ≤
        (5 : ℝ) ^ normals.length := by
  let initial : RationalEllipsoidTypedState n :=
    (fun _ => 0, 1)
  have hcast :
      (fun row column : Fin n =>
        (initial.2 row column : ℝ)) =
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext row column
    by_cases h : row = column
    · subst column
      simp [initial]
    · simp [initial, h]
  have hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (initial.2 row column : ℝ)) := by
    rw [hcast]
    exact Matrix.PosDef.one
  have hmargin :
      ∀ vector : Fin n → ℝ,
        (1 / (6 : ℝ) ^ ([] : List Unit).length) *
            (∑ index : Fin n,
              vector index ^ 2) ≤
          star vector ⬝ᵥ
            ((fun row column : Fin n =>
              (initial.2 row column : ℝ)) *ᵥ
              vector) := by
    intro vector
    rw [hcast]
    simp [dotProduct, pow_two]
  have hentry :
      ∀ row column : Fin n,
        |(initial.2 row column : ℝ)| ≤ 1 := by
    intro row column
    rw [show
      (initial.2 row column : ℝ) =
        (1 : Matrix (Fin n) (Fin n) ℝ)
          row column from
        congrFun (congrFun hcast row) column]
    by_cases h : row = column
    · subst column
      simp
    · simp [h]
  have hfold :=
    rationalEllipsoidGuardedTypedFold_entry_abs_le
      initial [] normals hn hshape hmargin
      hnormals 1 (by norm_num) hentry
  simpa only [mul_one, List.length_nil]
    using hfold

end SymPlGH.Bridge
