module

public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedStepStateSize
public import SymPlGH.Bridge.Rational.RationalEllipsoidGuardedFoldCenterGrowth

/-!
# State-word size along guarded physical cut sequences

The one-step state bound is monotone in the completed-cut count.
The preserved geometric and entry invariants therefore give one
uniform polynomial bound for every typed physical fold output.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

/-- Framed center and shape word budget at dimension `n` and cut
count `k`, including product and nested-list delimiters. -/
def rationalEllipsoidStateBitBudget (n k : ℕ) : ℕ :=
  let D := 64 * (n + k + 2) ^ 2
  let R := 2 * (n * (D + 1) + 1)
  2 * R + 1 + 2 * (n * (R + 1) + 1)

/-- The explicit state budget grows with completed-cut count. -/
theorem rationalEllipsoidStateBitBudget_mono
    (n k l : ℕ) (hkl : k ≤ l) :
    rationalEllipsoidStateBitBudget n k ≤
      rationalEllipsoidStateBitBudget n l := by
  have hD :
      64 * (n + k + 2) ^ 2 ≤
        64 * (n + l + 2) ^ 2 := by
    gcongr
  have hmulD := Nat.mul_le_mul_left n
    (Nat.add_le_add_right hD 1)
  have hR :
      2 * (n *
          (64 * (n + k + 2) ^ 2 + 1) + 1) ≤
        2 * (n *
          (64 * (n + l + 2) ^ 2 + 1) + 1) := by
    omega
  have hmulR := Nat.mul_le_mul_left n
    (Nat.add_le_add_right hR 1)
  dsimp [rationalEllipsoidStateBitBudget]
  omega

/-- A finite sequence of guarded cuts retains a uniform framed-state
bit bound, assuming its initial state already fits the budget at the
supplied completed-cut count. -/
theorem rationalEllipsoidGuardedTypedFold_state_bitSize_le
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
    (hinput :
      (prodBitEncoding
        (listBitEncoding ratBitEncoding)
        (listBitEncoding
          (listBitEncoding ratBitEncoding))).size
          (List.ofFn state.1,
            List.ofFn fun row : Fin n =>
              List.ofFn (state.2 row)) ≤
        rationalEllipsoidStateBitBudget
          n completed.length)
    (hnormals : ∀ normal ∈ normals,
      ∃ index : Fin n, normal index ≠ 0) :
    let result :=
      rationalEllipsoidGuardedTypedFold
        state completed normals
    (prodBitEncoding
      (listBitEncoding ratBitEncoding)
      (listBitEncoding
        (listBitEncoding ratBitEncoding))).size
          (List.ofFn result.1,
            List.ofFn fun row : Fin n =>
              List.ofFn (result.2 row)) ≤
      rationalEllipsoidStateBitBudget
        n (completed.length + normals.length) := by
  induction normals generalizing state completed with
  | nil =>
      simpa [rationalEllipsoidGuardedTypedFold]
        using hinput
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
      have hstepSize :=
        rationalEllipsoidGuardedStepProgram_state_bitSize_le
          state.1 state.2 normal completed
          hn hshape hnormal hentry hcenter
      have hphysical :=
        rationalEllipsoidGuardedTypedStep_physical_output
          state normal completed
      have hnextSize :
          (prodBitEncoding
            (listBitEncoding ratBitEncoding)
            (listBitEncoding
              (listBitEncoding ratBitEncoding))).size
                (List.ofFn next.1,
                  List.ofFn fun row : Fin n =>
                    List.ofFn (next.2 row)) ≤
            rationalEllipsoidStateBitBudget
              n (completed ++ [()]).length := by
        have hcurrent :
            (prodBitEncoding
              (listBitEncoding ratBitEncoding)
              (listBitEncoding
                (listBitEncoding ratBitEncoding))).size
                  (List.ofFn next.1,
                    List.ofFn fun row : Fin n =>
                      List.ofFn (next.2 row)) ≤
              rationalEllipsoidStateBitBudget
                n completed.length := by
          rw [← hphysical]
          simpa only [rationalEllipsoidStateBitBudget]
            using hstepSize
        exact hcurrent.trans
          (rationalEllipsoidStateBitBudget_mono
            n completed.length
            (completed ++ [()]).length
            (by simp))
      have htail :=
        induction next (completed ++ [()])
          hstep.1 hnextMargin hnextEntry
          hnextCenter hnextSize hrest
      simpa only [rationalEllipsoidGuardedTypedFold,
        List.length_cons, List.length_append,
        List.length_singleton, List.length_nil,
        zero_add, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using htail

/-- The zero-center identity-shape state fits the explicit budget
at zero completed cuts. -/
theorem rationalEllipsoidIdentityState_bitSize_le
    (n : ℕ) :
    (prodBitEncoding
      (listBitEncoding ratBitEncoding)
      (listBitEncoding
        (listBitEncoding ratBitEncoding))).size
          (List.ofFn (fun _ : Fin n => (0 : ℚ)),
            List.ofFn fun row : Fin n =>
              List.ofFn ((1 : Matrix (Fin n) (Fin n) ℚ) row)) ≤
      rationalEllipsoidStateBitBudget n 0 := by
  let D := 64 * (n + 2) ^ 2
  let R := 2 * (n * (D + 1) + 1)
  have hD : 20 ≤ D := by
    have h : 1 ≤ (n + 2) ^ 2 :=
      one_le_pow₀ (by omega)
    dsimp [D]
    omega
  have hzero :
      ratBitEncoding.size (0 : ℚ) ≤ D :=
    (by decide :
      ratBitEncoding.size (0 : ℚ) ≤ 20).trans hD
  have hone :
      ratBitEncoding.size (1 : ℚ) ≤ D :=
    (by decide :
      ratBitEncoding.size (1 : ℚ) ≤ 20).trans hD
  have hcenter :
      (listBitEncoding ratBitEncoding).size
          (List.ofFn
            (fun _ : Fin n => (0 : ℚ))) ≤ R := by
    have h := listBitEncoding_size_le
      ratBitEncoding
      (List.ofFn
        (fun _ : Fin n => (0 : ℚ)))
      D (by
        intro value hvalue
        obtain ⟨index, rfl⟩ :=
          List.mem_ofFn.mp hvalue
        exact hzero)
    simpa only [R, List.length_ofFn] using h
  have hrow (row : Fin n) :
      (listBitEncoding ratBitEncoding).size
          (List.ofFn
            ((1 : Matrix (Fin n) (Fin n) ℚ) row)) ≤
        R := by
    have hentries :
        ∀ value ∈
          List.ofFn
            ((1 : Matrix (Fin n) (Fin n) ℚ) row),
          ratBitEncoding.size value ≤ D := by
      intro value hvalue
      obtain ⟨column, rfl⟩ :=
        List.mem_ofFn.mp hvalue
      by_cases h : row = column
      · subst column
        simpa using hone
      · simpa [h] using hzero
    have h := listBitEncoding_size_le
      ratBitEncoding
      (List.ofFn
        ((1 : Matrix (Fin n) (Fin n) ℚ) row))
      D hentries
    simpa only [R, List.length_ofFn] using h
  have hshape :
      (listBitEncoding
        (listBitEncoding ratBitEncoding)).size
          (List.ofFn fun row : Fin n =>
            List.ofFn
              ((1 : Matrix (Fin n) (Fin n) ℚ) row)) ≤
        2 * (n * (R + 1) + 1) := by
    have h := listBitEncoding_size_le
      (listBitEncoding ratBitEncoding)
      (List.ofFn fun row : Fin n =>
        List.ofFn
          ((1 : Matrix (Fin n) (Fin n) ℚ) row))
      R (by
        intro values hvalue
        obtain ⟨row, rfl⟩ :=
          List.mem_ofFn.mp hvalue
        exact hrow row)
    simpa only [List.length_ofFn] using h
  dsimp [rationalEllipsoidStateBitBudget]
  rw [prodBitEncoding_size]
  dsimp only
  dsimp only [D, R] at hcenter hshape
  omega

/-- Starting at zero center and identity shape, every finite
sequence of nonzero guarded cuts prints a state word of size bounded
by the explicit polynomial in dimension and cut count. -/
theorem rationalEllipsoidGuardedTypedFold_identity_state_bitSize_le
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
    (prodBitEncoding
      (listBitEncoding ratBitEncoding)
      (listBitEncoding
        (listBitEncoding ratBitEncoding))).size
          (List.ofFn result.1,
            List.ofFn fun row : Fin n =>
              List.ofFn (result.2 row)) ≤
      rationalEllipsoidStateBitBudget
        n normals.length := by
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
  have hinput :=
    rationalEllipsoidIdentityState_bitSize_le n
  have hfold :=
    rationalEllipsoidGuardedTypedFold_state_bitSize_le
      initial [] normals hn
      hinitial.1
      (by simpa only [List.length_nil, pow_zero,
        one_mul] using hinitial.2)
      hentry hcenter hinput hnormals
  simpa only [List.length_nil, zero_add]
    using hfold

end SymPlGH.Bridge
