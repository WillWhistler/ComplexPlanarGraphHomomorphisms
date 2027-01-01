module

public import SymPlGH.Paper.Section46WeightedRows

/-!
# Trace identities after compression

Padding each letter on both sides by a common word preserves the row target
when the counts of that word vanish modulo eight. We can then restrict all
padded letter matrices to the image of the common factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix

/-- Move a common rectangular factor around the trace of a nonempty product. -/
private theorem rotate_product {α ι ν : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [DecidableEq ν] (J : Matrix ι ν ℂ) (X : α → Matrix ν ι ℂ)
    (w : List α) (hw : w ≠ []) :
    (w.map (fun i => X i * J)).prod.trace = (w.map (fun i => J * X i)).prod.trace := by
  have move (v : List α) :
      J * (v.map (fun i => X i * J)).prod = (v.map (fun i => J * X i)).prod * J := by
    induction v with
    | nil => simp
    | cons i v ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [Matrix.mul_assoc (X i), ih]
      simp only [Matrix.mul_assoc]
  cases w with
  | nil => exact (hw rfl).elim
  | cons i v =>
    simp only [List.map_cons, List.prod_cons]
    rw [Matrix.mul_assoc, move, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [Matrix.mul_assoc]

private def padWord {k : ℕ} (u w : List (Fin k)) := w.flatMap fun i => u ++ [i] ++ u

private theorem padWord_counts {k : ℕ} (u : List (Fin k)) (hu : ∀ a, u.count a % 8 = 0)
    (w : List (Fin k)) (a : Fin k) : (padWord u w).count a % 8 = w.count a % 8 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change ((u ++ [i] ++ u) ++ padWord u w).count a % 8 = ([i] ++ w).count a % 8
    simp only [List.count_append]
    rw [Nat.add_mod, Nat.add_mod _ (u.count a), Nat.add_mod (u.count a), hu, ih]
    simp

private theorem padWord_product {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Fin k → Matrix ι ι ℂ) (u w : List (Fin k)) :
    (w.map (fun i => (u.map A).prod * A i * (u.map A).prod)).prod =
      ((padWord u w).map A).prod := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [show padWord u (i :: w) = (u ++ [i] ++ u) ++ padWord u w from rfl]
    simp only [List.map_cons, List.prod_cons, ih, List.map_append, List.prod_append,
      List.map_nil, List.prod_nil, Matrix.mul_one]

/-- The same weighted trace identity holds for products of compressed sandwiches.
The equality `J D P = P` suffices, even if the image of `P` has dimension zero. -/
theorem sandwich_trace {h k : ℕ} {ι : Fin h → Type} [∀ g, Fintype (ι g)]
    [∀ g, DecidableEq (ι g)] (c : Fin h → ℂ) (A : ∀ g, Fin k → Matrix (ι g) (ι g) ℂ)
    (hA : ∀ w : List (Fin k), w ≠ [] → ∑ g, c g * (w.map (A g)).prod.trace = rowTarget w)
    (u : List (Fin k)) (hu : ∀ a, u.count a % 8 = 0) (n : Fin h → ℕ)
    (J : ∀ g, Matrix (ι g) (Fin (n g)) ℂ) (D : ∀ g, Matrix (Fin (n g)) (ι g) ℂ)
    (hr : ∀ g, J g * D g * (u.map (A g)).prod = (u.map (A g)).prod) :
    ∀ w : List (Fin k), w ≠ [] →
      ∑ g, c g * (w.map (fun i =>
        D g * ((u.map (A g)).prod * A g i * (u.map (A g)).prod) * J g)).prod.trace =
        rowTarget w := by
  intro w hw
  have hpad : padWord u w ≠ [] := by
    cases w with
    | nil => exact (hw rfl).elim
    | cons i w => simp [padWord]
  rw [← rowTarget_congr (padWord_counts u hu w), ← hA _ hpad]
  refine Finset.sum_congr rfl ?_
  intro g _
  let P := (u.map (A g)).prod
  let X (i : Fin k) := D g * (P * A g i * P)
  have hX : (fun i => J g * X i) = fun i => P * A g i * P := by
    funext i
    simp only [X, P, ← Matrix.mul_assoc, hr]
  rw [rotate_product (J g) X w hw, hX, padWord_product]

end SymPlGH.Paper.MatchgateCycles.Weighted
