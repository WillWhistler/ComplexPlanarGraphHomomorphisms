module

public import SymPlGH.Paper.Section14StepsWireSystem
public import SymPlGH.Paper.Section14StepsFiveWireStrings

@[expose] public section

attribute [local simp] Function.swap

/-!
# Strings and duals of wire types (Section 14.4 and Lemma 14.14)

* `passageArray_stringPass`, `passageArray_transpose`: a colour passes a string, and the dual of a wire, by
  arrays of orthogonal projections with sum `I` in every row and column (two summands with different
  intermediate colours are orthogonal in the first factor in which they differ).
* `isPassed_join`, `isPassed_dual`, `isPassed_string`: (W2) for strings and duals.
* `runsFrom_join`, `runsFrom_dual'`: the rule for strings and duals of Lemma 14.14, for wire types.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWireSystem

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsSquareRange
open scoped Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X X' : Type} [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X']

theorem kron_ite {p : Prop} [Decidable p] (A : Matrix X X ℂ) (B : Matrix X' X' ℂ) :
    A ⊗ₖ (if p then B else 0) = if p then A ⊗ₖ B else 0 := by split_ifs <;> simp

theorem ite_kron {p : Prop} [Decidable p] (A : Matrix X X ℂ) (B : Matrix X' X' ℂ) :
    (if p then A else 0) ⊗ₖ B = if p then A ⊗ₖ B else 0 := by split_ifs <;> simp

theorem passageArray_stringPass {L : ι → ι → Matrix X X ℂ} {L' : ι → ι → Matrix X' X' ℂ}
    (h : PassageArray L) (h' : PassageArray L') : PassageArray (stringPass L L') where
  herm z x := by
    simp only [stringPass, conjTranspose_sum, conjTranspose_kronecker, h.herm, h'.herm]
  row z x x' := by
    simp only [stringPass, Finset.sum_mul, Finset.mul_sum, ← mul_kronecker_mul, h'.row, kron_ite,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, h.row, ite_kron]
    have hi : ∀ a b, L a b * L a b = L a b := fun a b => by rw [h.row, if_pos rfl]
    have hz0 : ∀ a, x ≠ x' → L a x * L a x' = 0 := fun a hne => by rw [h.row, if_neg hne]
    by_cases hx : x = x' <;> simp [hx, hi, hz0]
  col z z' x := by
    simp only [stringPass, Finset.sum_mul, Finset.mul_sum, ← mul_kronecker_mul, h.col, ite_kron,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, h'.col, kron_ite]
    have hi : ∀ a b, L' a b * L' a b = L' a b := fun a b => by rw [h'.row, if_pos rfl]
    have hz0 : ∀ a, z ≠ z' → L' z a * L' z' a = 0 := fun a hne => by rw [h'.col, if_neg hne]
    by_cases hz : z = z' <;> simp [hz, hi, hz0]
  rowSum z := by
    simp only [stringPass]
    rw [Finset.sum_comm]
    simp only [← sum_kron', h.rowSum, ← kron_sum', h'.rowSum, one_kronecker_one]
  colSum x := by
    simp only [stringPass]
    rw [Finset.sum_comm]
    simp only [← kron_sum', h'.colSum, ← sum_kron', h.colSum, one_kronecker_one]

theorem passageArray_transpose {L : ι → ι → Matrix X X ℂ} (h : PassageArray L) :
    PassageArray (fun z x => (L x z)ᵀ) where
  herm z x := by
    have := h.herm x z
    ext a b
    have e := congrFun (congrFun this b) a
    simp only [conjTranspose_apply, transpose_apply] at e ⊢
    exact e
  row z x x' := by
    rw [← transpose_mul, h.col]
    by_cases hx : x = x'
    · subst hx; simp
    · rw [if_neg (Ne.symm hx), if_neg hx, transpose_zero]
  col z z' x := by
    rw [← transpose_mul, h.row]
    by_cases hz : z = z'
    · subst hz; simp
    · rw [if_neg (Ne.symm hz), if_neg hz, transpose_zero]
  rowSum z := by rw [← transpose_sum, h.colSum, transpose_one]
  colSum x := by rw [← transpose_sum, h.rowSum, transpose_one]

namespace WireType

theorem isPassed_join {W₁ W₂ : WireType ι} (h₁ : W₁.IsPassed) (h₂ : W₂.IsPassed) : (join W₁ W₂).IsPassed :=
  ⟨passageArray_stringPass h₁.1 h₂.1, passageArray_stringPass h₁.2 h₂.2⟩

theorem isPassed_dual {W : WireType ι} (h : W.IsPassed) : W.dual.IsPassed :=
  ⟨passageArray_transpose h.1, passageArray_transpose h.2⟩

theorem passageArray_unit : PassageArray (fun z x : ι => if z = x then (1 : Matrix Unit Unit ℂ) else 0) where
  herm z x := by split_ifs <;> simp
  row z x x' := by by_cases h1 : z = x <;> by_cases h2 : z = x' <;> by_cases h3 : x = x' <;> simp_all
  col z z' x := by by_cases h1 : z = x <;> by_cases h2 : z' = x <;> by_cases h3 : z = z' <;> simp_all
  rowSum z := by rw [Finset.sum_ite_eq]; simp
  colSum x := by rw [Finset.sum_ite_eq']; simp

theorem isPassed_empty : (empty : WireType ι).IsPassed := ⟨passageArray_unit, passageArray_unit⟩

theorem isPassed_string : ∀ {Ws : List (WireType ι)}, (∀ W ∈ Ws, W.IsPassed) → (string Ws).IsPassed
  | [], _ => isPassed_empty
  | [W], h => h W (List.mem_singleton_self _)
  | W :: V :: Ws, h => isPassed_join (h W (List.mem_cons_self ..))
      (isPassed_string fun U hU => h U (List.mem_cons_of_mem _ hU))

theorem runsFrom_join {C : Matrix ι ι ℂ} {a b e : ℤ} {W₁ W₂ : WireType ι} (h₁ : RunsFrom C W₁.L W₁.R a b)
    (h₂ : RunsFrom C W₂.L W₂.R b e) : RunsFrom C (join W₁ W₂).L (join W₁ W₂).R a e :=
  runsFrom_string h₁ h₂

theorem runsFrom_dual' {C : Matrix ι ι ℂ} {a b : ℤ} {W : WireType ι} (h : RunsFrom C W.L W.R a b) :
    RunsFrom C W.dual.L W.dual.R b a :=
  runsFrom_dual h

end WireType

end SymPlGH.Paper.StepsWireSystem
