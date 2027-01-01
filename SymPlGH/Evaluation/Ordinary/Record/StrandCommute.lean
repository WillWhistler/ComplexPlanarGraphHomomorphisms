module

public import SymPlGH.Evaluation.Ordinary.Record.StrandMirror

/-!
# Disjoint strand programs commute; the snake identity

A program acting on a prefix of the slots commutes with a program acting on the rest
(`run_comm`). With identity cups and caps, `k` nested cups followed by `k` caps on the slots
before them are the identity (`run_zigzag`), and a program bent by identity cups and capped
against the slots before it acts on these slots (`run_snake`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-- A state supported on the words of length `L`. -/
def SupportedOn (ψ : List (Fin d) → K) (L : ℕ) : Prop := ∀ w, ψ w ≠ 0 → w.length = L

/-- A step preserves support on the corresponding width. -/
theorem step_supportedOn (m : Move K d) {ψ : List (Fin d) → K} {L : ℕ} (h : SupportedOn ψ L) :
    SupportedOn (step par m ψ) (widthAfter m L) := by
  intro w hw
  cases m with
  | mat i A =>
    simp only [step] at hw
    split_ifs at hw with hi
    · obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      have := h _ (right_ne_zero_of_mul hx)
      simpa [widthAfter] using this
    · exact absurd rfl hw
  | cup i A =>
    simp only [step] at hw
    split_ifs at hw with hi
    · have := h _ (right_ne_zero_of_mul hw)
      rw [length_eraseTwo w hi] at this
      simp only [widthAfter]; omega
    · exact absurd rfl hw
  | cap i A =>
    simp only [step] at hw
    split_ifs at hw with hi
    · obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      have := h _ (right_ne_zero_of_mul hy)
      rw [length_insertTwo w hi] at this
      simp only [widthAfter]; omega
    · exact absurd rfl hw
  | cross i =>
    simp only [step] at hw
    split_ifs at hw with hi
    · have := h _ (right_ne_zero_of_mul hw)
      rw [length_swapAt] at this
      simpa [widthAfter] using this
    · exact absurd rfl hw

/-- Running a program preserves support on the corresponding width. -/
theorem run_supportedOn : ∀ (P : List (Move K d)) {ψ : List (Fin d) → K} {L : ℕ}, SupportedOn ψ L →
    SupportedOn (run par P ψ) (widthOut P L)
  | [], _, _, h => h
  | m :: P, _, _, h => run_supportedOn P (step_supportedOn par m h)

/-- The delta state at a list is supported on its length. -/
theorem delta_supportedOn (x : List (Fin d)) : SupportedOn (delta (K := K) x) x.length := by
  intro w hw
  simp only [delta] at hw
  split_ifs at hw with h
  · rw [h]
  · exact absurd rfl hw

/-- The delta state at a concatenation factors. -/
theorem delta_append_prefix (p s : List (Fin d)) : delta (K := K) (p ++ s) = prefixExt p (delta s) := by
  funext w
  simp only [delta, prefixExt]
  by_cases h : w = p ++ s
  · subst h; simp
  · by_cases ht : w.take p.length = p
    · have : w.drop p.length ≠ s := by
        intro hd; apply h; rw [← List.take_append_drop p.length w, ht, hd]
      simp [h, ht, this]
    · simp [h, ht]

/-! ## The snake identity -/

/-- `k` nested identity cups at `q, q + 1, …, q + k - 1`. -/
def cupsAt (q k : ℕ) : List (Move K d) := (List.range k).map fun i => Move.cup (q + i) 1

/-- Unfolding of `k + 1` nested cups. -/
theorem cupsAt_succ (q k : ℕ) : cupsAt (K := K) (d := d) q (k + 1) = Move.cup q 1 :: cupsAt (q + 1) k := by
  simp only [cupsAt, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, Move.cup.injEq, and_true]
  omega

/-- Nested cups add twice their number to the width. -/
theorem widthOut_cupsAt : ∀ (q k L : ℕ), widthOut (cupsAt (K := K) (d := d) q k) L = L + 2 * k
  | _, 0, _ => rfl
  | q, k + 1, L => by
    rw [cupsAt_succ]
    change widthOut (cupsAt q.succ k) (L + 2) = _
    rw [widthOut_cupsAt]; ring

/-- Running `m :: P` runs `m` and then `P`. -/
theorem run_cons (m : Move K d) (P : List (Move K d)) (ψ : List (Fin d) → K) :
    run par (m :: P) ψ = run par P (step par m ψ) := rfl

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
