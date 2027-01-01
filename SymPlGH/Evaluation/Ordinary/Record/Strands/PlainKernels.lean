module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ScalarCaps
public import SymPlGH.Evaluation.Ordinary.Record.StrandMirror

/-!
# The kernels of programs with diagonal letters in front

See Lemma 17.27. A letter with a diagonal matrix on a word state multiplies it by the entry of
the diagonal at the position of the letter (`step_mat_diagonal_delta`), and a crossing exchanges two positions with
the sign of the crossing (`step_cross_delta`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-- **A diagonal letter on a word state** multiplies it by the diagonal entry at the position of the letter. -/
theorem step_mat_diagonal_delta (i : ℕ) (r : Fin d → K) (w : List (Fin d)) :
    step par (.mat i (Matrix.diagonal r)) (delta w) = (if i < w.length then r (at' w i) else 0) • delta w := by
  funext u
  simp only [step, Pi.smul_apply, smul_eq_mul, delta, Matrix.diagonal_apply]
  by_cases hi : i < u.length
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hi), Finset.sum_eq_single (at' u i)]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ArcState.set_at'_self u hi]
      by_cases hu : u = w
      · subst hu
        rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
      · simp [hu]
    · intro z _ hz
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun e => hz e.symm), zero_mul]
    · simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
    by_cases hu : u = w
    · subst hu
      rw [ite_eq_right_of_eq_false _ _ (eq_false hi), zero_mul]
    · simp [hu]

/-- **A crossing on a word state** exchanges the two positions of the crossing, with its sign. -/
theorem step_cross_delta (i : ℕ) (w : List (Fin d)) :
    step par (Move.cross (K := K) i) (delta w) =
      (if i + 1 < w.length then bitSign (K := K) (par (at' w i) * par (at' w (i + 1))) else 0) •
        delta (K := K) (swapAt w i) := by
  funext u
  simp only [step, Pi.smul_apply, smul_eq_mul, delta]
  by_cases hu : u = swapAt w i
  · subst hu
    by_cases hi : i + 1 < w.length
    · have hl : i + 1 < (swapAt w i).length := by simpa [swapAt] using hi
      rw [ite_eq_left_of_eq_true _ _ (eq_true hl), ite_eq_left_of_eq_true _ _ (eq_true hi),
        swapAt_swapAt w hi, ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl),
        mul_one, mul_one]
      congr 1
      rw [at'_swapAt w i hi, at'_swapAt w i hi, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]
    · have hl : ¬ i + 1 < (swapAt w i).length := by simpa [swapAt] using hi
      rw [ite_eq_right_of_eq_false _ _ (eq_false hl), ite_eq_right_of_eq_false _ _ (eq_false hi), zero_mul]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hu), mul_zero]
    by_cases hi : i + 1 < u.length
    · have hne : ¬ swapAt u i = w := fun e => hu (by rw [← e, swapAt_swapAt u hi])
      rw [ite_eq_left_of_eq_true _ _ (eq_true hi), ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]

/-- A program starting with a diagonal letter, on a word state. -/
theorem run_mat_diagonal_cons (i : ℕ) (r : Fin d → K) (P : List (Move K d)) (w : List (Fin d)) :
    run par (.mat i (Matrix.diagonal r) :: P) (delta w) =
      (if i < w.length then r (at' w i) else 0) • run par P (delta w) := by
  simp only [run, List.foldl_cons]
  rw [step_mat_diagonal_delta]
  exact run_smul par P _ _

/-- A program starting with a crossing, on a word state. -/
theorem run_cross_cons (i : ℕ) (P : List (Move K d)) (w : List (Fin d)) :
    run par (.cross i :: P) (delta w) =
      (if i + 1 < w.length then bitSign (K := K) (par (at' w i) * par (at' w (i + 1))) else 0) •
        run par P (delta (swapAt w i)) := by
  simp only [run, List.foldl_cons]
  rw [step_cross_delta]
  exact run_smul par P _ _

/-- **The kernel of a line swap read at its faces** with diagonal reader letters on the four input strands and
diagonal marks on the four output strands: the readers at the input, the signs of the four crossings of the two lines,
the scalar letter on the first strand of the second line and the marks at the output. -/
theorem kern_swapP_apply (r₀ r₁ r₂ r₃ m₀ m₁ m₂ m₃ : Fin d → K) (S : Matrix (Fin d) (Fin d) K)
    (y₀ y₁ y₂ y₃ x₀ x₁ x₂ x₃ : Fin d) :
    kern par [.mat 0 (diagonal r₀), .mat 1 (diagonal r₁), .mat 2 (diagonal r₂), .mat 3 (diagonal r₃),
        .cross 1, .cross 0, .cross 2, .cross 1, .mat 0 S, .mat 0 (diagonal m₀), .mat 1 (diagonal m₁),
        .mat 2 (diagonal m₂), .mat 3 (diagonal m₃)] [y₀, y₁, y₂, y₃] [x₀, x₁, x₂, x₃] =
      r₀ x₀ * r₁ x₁ * r₂ x₂ * r₃ x₃ *
        (bitSign (K := K) (par x₁ * par x₂) * bitSign (K := K) (par x₀ * par x₂) *
          bitSign (K := K) (par x₁ * par x₃) * bitSign (K := K) (par x₀ * par x₃)) *
        (m₀ y₀ * S y₀ x₂ * (if y₁ = x₃ then m₁ y₁ else 0) * (if y₂ = x₀ then m₂ y₂ else 0) *
          (if y₃ = x₁ then m₃ y₃ else 0)) := by
  simp only [kern, run_mat_diagonal_cons, run_cross_cons, Pi.smul_apply, smul_eq_mul]
  simp only [at', swapAt, List.length_cons, List.length_nil, List.getD_cons_zero, List.getD_cons_succ,
    List.set_cons_zero, List.set_cons_succ, Nat.reduceAdd, Nat.succ_lt_succ_iff, ↓reduceIte, Nat.ofNat_pos,
    Nat.one_lt_ofNat]
  simp only [run, List.foldl_cons, List.foldl_nil, step, delta]
  simp [at', ite_and, mul_ite, Finset.sum_ite_eq', diagonal_apply]
  by_cases h₁ : y₁ = x₃
  · by_cases h₂ : y₂ = x₀
    · by_cases h₃ : y₃ = x₁
      · simp [h₁, h₂, h₃]
        ring
      · simp [h₃]
    · simp [h₂]
  · simp [h₁]

/-- **A cup at the front at the end of a program** puts its two strands in front of the output, with the entry of its
letter. -/
theorem kern_append_cup0 (P : List (Move K d)) (C : Matrix (Fin d) (Fin d) K) (u₀ u₁ : Fin d)
    (y x : List (Fin d)) :
    kern par (P ++ [.cup 0 C]) (u₀ :: u₁ :: y) x = C u₁ u₀ * kern par P y x := by
  simp only [kern, run, List.foldl_append, List.foldl_cons, List.foldl_nil, step]
  simp [at', eraseTwo]

/-- **Cups at the front at the end of a program** put their strand pairs in front of the output, the last cup in
front, with the entries of their letters. -/
theorem kern_append_cups0 : ∀ (P : List (Move K d)) (cs : List (Matrix (Fin d) (Fin d) K × Fin d × Fin d))
    (y x : List (Fin d)),
    kern par (P ++ cs.map fun c => .cup 0 c.1) ((cs.reverse.flatMap fun c => [c.2.1, c.2.2]) ++ y) x =
      (cs.map fun c => c.1 c.2.2 c.2.1).prod * kern par P y x
  | P, [], y, x => by simp
  | P, c :: cs, y, x => by
    have h := kern_append_cups0 (P ++ [.cup 0 c.1]) cs (c.2.1 :: c.2.2 :: y) x
    have e₁ : P ++ (c :: cs).map (fun c => Move.cup 0 c.1) =
        (P ++ [.cup 0 c.1]) ++ cs.map (fun c => Move.cup 0 c.1) := by simp
    have e₂ : ((c :: cs).reverse.flatMap fun c => [c.2.1, c.2.2]) ++ y =
        (cs.reverse.flatMap fun c => [c.2.1, c.2.2]) ++ (c.2.1 :: c.2.2 :: y) := by simp
    rw [e₁, e₂, h, kern_append_cup0, List.map_cons, List.prod_cons]
    ring

/-- **The kernel of the letters of a block on the strands of `A`** with diagonal reader letters in front. -/
theorem kern_blockA_apply (r₀ r₁ : Fin d → K) (B₀ B₁ : Matrix (Fin d) (Fin d) K) (y₀ y₁ x₀ x₁ : Fin d) :
    kern par [.mat 0 (diagonal r₀), .mat 1 (diagonal r₁), .mat 0 B₀, .mat 1 B₁] [y₀, y₁] [x₀, x₁] =
      r₀ x₀ * r₁ x₁ * (B₀ y₀ x₀ * B₁ y₁ x₁) := by
  simp only [kern, run_mat_diagonal_cons, Pi.smul_apply, smul_eq_mul]
  simp only [run, List.foldl_cons, List.foldl_nil, step, delta]
  simp [at', ite_and, mul_ite, Finset.sum_ite_eq']
  ring

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
