module

public import SymPlGH.Bridge.Rational.RationalEllipsoidDeterminantPrecision
public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedEntryGrowth
public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedFoldDetMargin

/-!
# Determinant contraction of guarded physical cut sequences

The source-paid outer precision makes each typed physical step
contract its determinant. The preserved margin and entry bounds pay
for the same estimate at every subsequent cut.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

/-- One typed guarded step contracts its determinant under the
invariants carried by a prior sequence of cuts. -/
theorem rationalEllipsoidGuardedTypedStep_det_contracts
    {n : ℕ}
    (state : RationalEllipsoidTypedState n)
    (normal : Fin n → ℚ)
    (completed : List Unit)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (state.2 row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (hmargin : ∀ vector : Fin n → ℝ,
      (1 / (6 : ℝ) ^ completed.length) *
          (∑ index : Fin n,
            vector index ^ 2) ≤
        star vector ⬝ᵥ
          ((fun row column : Fin n =>
            (state.2 row column : ℝ)) *ᵥ vector))
    (hentry : ∀ row column : Fin n,
      |(state.2 row column : ℝ)| ≤
        (5 : ℝ) ^ completed.length) :
    Matrix.det
        (fun row column : Fin n =>
          ((rationalEllipsoidGuardedTypedStep
            state normal completed).2 row column : ℝ)) ≤
      (1 - 1 / (8 * (n : ℝ))) *
        Matrix.det
          (fun row column : Fin n =>
            (state.2 row column : ℝ)) := by
  have hdet := matrix_det_ge_margin_pow
    (fun row column : Fin n =>
      (state.2 row column : ℝ))
    hshape
    (1 / (6 : ℝ) ^ completed.length)
    (by positivity) hmargin
  simpa only [rationalEllipsoidGuardedTypedStep] using
    rationalEllipsoidGuardedStepProgram_shape_det_contracts
      state.1 state.2 normal completed
      hn hshape hnormal hentry hdet

/-- A finite sequence of nonzero guarded cuts contracts determinant
by the product of its physical one-step factors. -/
theorem rationalEllipsoidGuardedTypedFold_det_contracts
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
    (hnormals : ∀ normal ∈ normals,
      ∃ index : Fin n, normal index ≠ 0) :
    let result :=
      rationalEllipsoidGuardedTypedFold
        state completed normals
    Matrix.det
        (fun row column : Fin n =>
          (result.2 row column : ℝ)) ≤
      (1 - 1 / (8 * (n : ℝ))) ^ normals.length *
        Matrix.det
          (fun row column : Fin n =>
            (state.2 row column : ℝ)) := by
  induction normals generalizing state completed with
  | nil =>
      simp [rationalEllipsoidGuardedTypedFold]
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
      have hstepDet :=
        rationalEllipsoidGuardedTypedStep_det_contracts
          state normal completed
          hn hshape hnormal hmargin hentry
      have htail :=
        induction next (completed ++ [()])
          hstep.1 hnextMargin hnextEntry hrest
      have hfactor :
          0 ≤ 1 - 1 / (8 * (n : ℝ)) := by
        have hnReal : (2 : ℝ) ≤ n := by
          exact_mod_cast hn
        apply sub_nonneg.mpr
        apply (div_le_iff₀ (by positivity :
          (0 : ℝ) < 8 * n)).2
        nlinarith
      have hfactorPow :
          0 ≤
            (1 - 1 / (8 * (n : ℝ))) ^
              rest.length :=
        pow_nonneg hfactor _
      dsimp only at htail ⊢
      calc
        Matrix.det
            (fun row column : Fin n =>
              ((rationalEllipsoidGuardedTypedFold
                state completed
                (normal :: rest)).2 row column : ℝ)) =
          Matrix.det
            (fun row column : Fin n =>
              ((rationalEllipsoidGuardedTypedFold
                next (completed ++ [()])
                rest).2 row column : ℝ)) := rfl
        _ ≤
          (1 - 1 / (8 * (n : ℝ))) ^ rest.length *
            Matrix.det
              (fun row column : Fin n =>
                (next.2 row column : ℝ)) := htail
        _ ≤
          (1 - 1 / (8 * (n : ℝ))) ^ rest.length *
            ((1 - 1 / (8 * (n : ℝ))) *
              Matrix.det
                (fun row column : Fin n =>
                  (state.2 row column : ℝ))) :=
          mul_le_mul_of_nonneg_left hstepDet hfactorPow
        _ =
          (1 - 1 / (8 * (n : ℝ))) ^
              (normal :: rest).length *
            Matrix.det
              (fun row column : Fin n =>
                (state.2 row column : ℝ)) := by
          simp only [List.length_cons, pow_succ]
          ring

/-- From the identity shape, `k` physical guarded cuts leave
determinant at most `(1−1/(8n))^k`. -/
theorem rationalEllipsoidGuardedTypedFold_identity_det_le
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
    Matrix.det
        (fun row column : Fin n =>
          (result.2 row column : ℝ)) ≤
      (1 - 1 / (8 * (n : ℝ))) ^ normals.length := by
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
              (initial.2 row column : ℝ)) *ᵥ vector) := by
    intro vector
    rw [hcast]
    simp [dotProduct, pow_two]
  have hentry :
      ∀ row column : Fin n,
        |(initial.2 row column : ℝ)| ≤
          (5 : ℝ) ^ ([] : List Unit).length := by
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
    rationalEllipsoidGuardedTypedFold_det_contracts
      initial [] normals hn hshape hmargin
      hentry hnormals
  simpa only [List.length_nil, zero_add,
    hcast, Matrix.det_one, mul_one] using hfold

end SymPlGH.Bridge
