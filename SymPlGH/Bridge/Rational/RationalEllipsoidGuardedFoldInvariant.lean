module

public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedStepFinite

/-!
# Typed finite central-cut sequence

The typed readout of the physical guarded step can be iterated along a
finite sequence of supplied nonzero cut normals. The geometric shape
margin and positive definiteness are preserved at every prefix.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

/-- A finite rational center and shape. -/
abbrev RationalEllipsoidTypedState (n : ℕ) :=
  (Fin n → ℚ) × Matrix (Fin n) (Fin n) ℚ

/-- Typed readout of one physical guarded cut. -/
noncomputable def rationalEllipsoidGuardedTypedStep
    {n : ℕ}
    (state : RationalEllipsoidTypedState n)
    (normal : Fin n → ℚ)
    (completed : List Unit) :
    RationalEllipsoidTypedState n :=
  let output :=
    rationalEllipsoidGuardedStepProgram.run
      ((List.ofFn state.1,
          List.ofFn fun row : Fin n =>
            List.ofFn (state.2 row)),
        (List.ofFn normal, completed))
  (fun index => output.1[index.val]!,
    fun row column =>
      (output.2[row.val]!)[column.val]!)

private theorem ofFn_getElem_bang
    {α : Type} [Inhabited α]
    {n : ℕ} (values : Fin n → α) (index : Fin n) :
    (List.ofFn values)[index.val]! = values index := by
  simp

/-- A finite physical step prints exactly the canonical framed lists
of its typed readout. -/
theorem rationalEllipsoidGuardedTypedStep_physical_output
    {n : ℕ}
    (state : RationalEllipsoidTypedState n)
    (normal : Fin n → ℚ)
    (completed : List Unit) :
    rationalEllipsoidGuardedStepProgram.run
        ((List.ofFn state.1,
            List.ofFn fun row : Fin n =>
              List.ofFn (state.2 row)),
          (List.ofFn normal, completed)) =
      (List.ofFn
        (rationalEllipsoidGuardedTypedStep
          state normal completed).1,
       List.ofFn fun row : Fin n =>
         List.ofFn
           ((rationalEllipsoidGuardedTypedStep
             state normal completed).2 row)) := by
  let output :=
    rationalEllipsoidGuardedStepProgram.run
      ((List.ofFn state.1,
          List.ofFn fun row : Fin n =>
            List.ofFn (state.2 row)),
        (List.ofFn normal, completed))
  have hformat :
      ∃ nextCenter : Fin n → ℚ,
        ∃ nextShape : Matrix (Fin n) (Fin n) ℚ,
          output =
            (List.ofFn nextCenter,
              List.ofFn fun row : Fin n =>
                List.ofFn (nextShape row)) := by
    dsimp [output]
    rw [rationalEllipsoidGuardedStepProgram_run,
      rationalQuadraticFormProgram_finite,
      rationalEllipsoidCentralStepProgram_finite]
    exact ⟨_, _, rfl⟩
  obtain ⟨nextCenter, nextShape, hformat⟩ := hformat
  change
    output =
      (List.ofFn fun index : Fin n =>
        output.1[index.val]!,
       List.ofFn fun row : Fin n =>
         List.ofFn fun column : Fin n =>
           (output.2[row.val]!)[column.val]!)
  rw [hformat]
  simp only [ofFn_getElem_bang]

/-- One typed physical step retains the next geometric shape margin. -/
theorem rationalEllipsoidGuardedTypedStep_shape_invariant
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
            (state.2 row column : ℝ)) *ᵥ vector)) :
    Matrix.PosDef
        (fun row column : Fin n =>
          ((rationalEllipsoidGuardedTypedStep
            state normal completed).2 row column : ℝ)) ∧
      ∀ vector : Fin n → ℝ,
        (1 / (6 : ℝ) ^ (completed.length + 1)) *
            (∑ index : Fin n,
              vector index ^ 2) ≤
          star vector ⬝ᵥ
            ((fun row column : Fin n =>
              ((rationalEllipsoidGuardedTypedStep
                state normal completed).2 row column : ℝ)) *ᵥ
              vector) := by
  simpa only [rationalEllipsoidGuardedTypedStep] using
    rationalEllipsoidGuardedStepProgram_shape_invariant
      state.1 state.2 normal completed
      hn hshape hnormal hmargin

/-- Iterate typed readouts of the same physical guarded step,
appending one marker after each completed cut. -/
noncomputable def rationalEllipsoidGuardedTypedFold
    {n : ℕ}
    (state : RationalEllipsoidTypedState n)
    (completed : List Unit) :
    List (Fin n → ℚ) →
      RationalEllipsoidTypedState n
  | [] => state
  | normal :: rest =>
      rationalEllipsoidGuardedTypedFold
        (rationalEllipsoidGuardedTypedStep
          state normal completed)
        (completed ++ [()])
        rest

/-- Every finite sequence of nonzero supplied cuts preserves the
positive-definite shape and advances the explicit margin exponent. -/
theorem rationalEllipsoidGuardedTypedFold_shape_invariant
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
      ∃ index : Fin n, normal index ≠ 0) :
    let result :=
      rationalEllipsoidGuardedTypedFold
        state completed normals
    Matrix.PosDef
        (fun row column : Fin n =>
          (result.2 row column : ℝ)) ∧
      ∀ vector : Fin n → ℝ,
        (1 / (6 : ℝ) ^
            (completed.length + normals.length)) *
            (∑ index : Fin n,
              vector index ^ 2) ≤
          star vector ⬝ᵥ
            ((fun row column : Fin n =>
              (result.2 row column : ℝ)) *ᵥ
              vector) := by
  induction normals generalizing state completed with
  | nil =>
      simpa [rationalEllipsoidGuardedTypedFold]
        using And.intro hshape hmargin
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
      have hstep :=
        rationalEllipsoidGuardedTypedStep_shape_invariant
          state normal completed hn hshape hnormal hmargin
      have hnextMargin :
          ∀ vector : Fin n → ℝ,
            (1 / (6 : ℝ) ^
                (completed ++ [()]).length) *
                (∑ index : Fin n,
                  vector index ^ 2) ≤
              star vector ⬝ᵥ
                ((fun row column : Fin n =>
                  ((rationalEllipsoidGuardedTypedStep
                    state normal completed).2
                      row column : ℝ)) *ᵥ
                  vector) := by
        simpa only [List.length_append,
          List.length_singleton, Nat.add_comm] using
          hstep.2
      have htail :=
        induction
          (rationalEllipsoidGuardedTypedStep
            state normal completed)
          (completed ++ [()])
          hstep.1 hnextMargin hrest
      simpa only [rationalEllipsoidGuardedTypedFold,
        List.length_cons, List.length_append,
        List.length_singleton, List.length_nil,
        zero_add, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using
        htail

/-- The identity shape starts the finite guarded sequence with margin
one. Every supplied nonzero cut then retains the explicit margin. -/
theorem rationalEllipsoidGuardedTypedFold_identity_shape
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
    Matrix.PosDef
        (fun row column : Fin n =>
          (result.2 row column : ℝ)) ∧
      ∀ vector : Fin n → ℝ,
        (1 / (6 : ℝ) ^ normals.length) *
            (∑ index : Fin n,
              vector index ^ 2) ≤
          star vector ⬝ᵥ
            ((fun row column : Fin n =>
              (result.2 row column : ℝ)) *ᵥ
              vector) := by
  dsimp only
  let initial : RationalEllipsoidTypedState n :=
    (fun _ => 0, 1)
  have hcast :
      (fun row column : Fin n =>
        ((1 : Matrix (Fin n) (Fin n) ℚ)
          row column : ℝ)) =
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext row column
    by_cases h : row = column
    · subst column
      simp
    · simp [h]
  have hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (initial.2 row column : ℝ)) := by
    rw [show
      (fun row column : Fin n =>
        (initial.2 row column : ℝ)) =
        (1 : Matrix (Fin n) (Fin n) ℝ) from hcast]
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
    rw [show
      (fun row column : Fin n =>
        (initial.2 row column : ℝ)) =
        (1 : Matrix (Fin n) (Fin n) ℝ) from hcast]
    simp [dotProduct, pow_two]
  simpa only [List.length_nil, zero_add] using
    (rationalEllipsoidGuardedTypedFold_shape_invariant
      initial [] normals hn hshape hmargin hnormals)

end SymPlGH.Bridge
