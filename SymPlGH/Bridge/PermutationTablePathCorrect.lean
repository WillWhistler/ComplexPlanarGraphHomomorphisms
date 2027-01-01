module

public import SymPlGH.Core.PermutationTableAdjacentWord
public import SymPlGH.Complexity.Structured.PermutationTablePath
public import Mathlib.Data.List.Intervals

/-!
# Correctness of the source-paid adjacent path machine

On endpoints within a framed table, the standard TM2 path program emits
the same index word as the executable adjacent transposition constructor.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Core

private theorem filter_range_closed_open
    (size lower upper : ℕ) (hupper : upper ≤ size) :
    (List.range size).filter
      (fun index => lower ≤ index ∧ index < upper) =
        List.Ico lower upper := by
  rw [← List.Ico.zero_bot size]
  have hfilter :
      (List.Ico 0 size).filter
          (fun index => lower ≤ index ∧ index < upper) =
        ((List.Ico 0 size).filter
            (fun index => index < upper)).filter
          (fun index => lower ≤ index) := by
    rw [List.filter_filter]
    congr 1
  rw [hfilter, List.Ico.filter_lt, min_eq_right hupper,
    List.Ico.filter_le]
  simp

private theorem filter_range_open_open
    (size lower upper : ℕ) (hupper : upper ≤ size) :
    (List.range size).filter
      (fun index => lower < index ∧ index < upper) =
        List.Ico (lower + 1) upper := by
  rw [show (List.range size).filter
      (fun index => lower < index ∧ index < upper) =
      (List.range size).filter
        (fun index => lower + 1 ≤ index ∧ index < upper) by
    congr 1]
  exact filter_range_closed_open size (lower + 1) upper hupper

private theorem adjacentSwapWordLt_eq_interval (n : ℕ) :
    ∀ upper : Fin (n + 1), ∀ lower : Fin (n + 1),
      (hlower : lower < upper) →
      (adjacentSwapWordLt n upper lower hlower).map Fin.val =
        (List.Ico lower.val upper.val).reverse ++
          List.Ico (lower.val + 1) upper.val := by
  intro upper
  induction upper using Fin.induction with
  | zero =>
      intro lower hlower
      exact False.elim ((Fin.not_lt_zero lower) hlower)
  | succ upper ih =>
      intro lower hlower
      have hle : lower ≤ upper.castSucc :=
        Fin.le_castSucc_iff.mpr hlower
      rcases hle.eq_or_lt with heq | hlt
      · subst lower
        simp [adjacentSwapWordLt, List.Ico.succ_singleton]
      · have hstep : adjacentSwapWordLt n upper.succ lower hlower =
            upper :: adjacentSwapWordLt n upper.castSucc lower hlt ++
              [upper] := by
          unfold adjacentSwapWordLt
          rw [Fin.induction_succ]
          simp [hlt.ne]
        rw [hstep]
        simp only [List.map_cons, List.map_append,
          ih lower hlt, Fin.val_succ, Fin.val_castSucc]
        have hfirst : lower.val ≤ upper.val := by
          have := (Fin.le_iff_val_le_val).mp (Fin.le_of_lt hlt)
          simpa only [Fin.val_castSucc] using this
        have hsecond : lower.val + 1 ≤ upper.val := by
          have := (Fin.lt_def).mp hlt
          simp only [Fin.val_castSucc] at this
          omega
        rw [List.Ico.succ_top hfirst,
          List.Ico.succ_top hsecond]
        simp [List.reverse_append, List.append_assoc]

/-- The source-paid path program emits the exact executable adjacent
word for any transposition of actual table positions. -/
theorem tableTranspositionPath_eq_adjacentSwapWord
    (n : ℕ) (first second : Fin (n + 1))
    (table : List ℕ) (htable : table.length = n + 1) :
    tableTranspositionPath.run
        ((first.val, second.val), table) =
      (adjacentSwapWord n first second).map Fin.val := by
  rw [tableTranspositionPath_run]
  dsimp only
  rcases lt_trichotomy first second with hlt | heq | hgt
  · have hltNat : first.val < second.val := (Fin.lt_def).mp hlt
    have hupper : second.val ≤ table.length := by omega
    rw [min_eq_left hltNat.le, max_eq_right hltNat.le,
      filter_range_closed_open _ _ _ hupper,
      filter_range_open_open _ _ _ hupper]
    rw [adjacentSwapWord]
    simp only [dite_eq_left hlt]
    exact (adjacentSwapWordLt_eq_interval n second first hlt).symm
  · subst second
    have hupper : first.val ≤ table.length := by omega
    rw [min_self, max_self,
      filter_range_closed_open _ _ _ hupper,
      filter_range_open_open _ _ _ hupper]
    simp [adjacentSwapWord]
  · have hgtNat : second.val < first.val := (Fin.lt_def).mp hgt
    have hupper : first.val ≤ table.length := by omega
    rw [min_eq_right hgtNat.le, max_eq_left hgtNat.le,
      filter_range_closed_open _ _ _ hupper,
      filter_range_open_open _ _ _ hupper]
    rw [adjacentSwapWord]
    simp only [dite_eq_right (not_lt_of_ge (le_of_lt hgt)), dite_eq_left hgt]
    exact (adjacentSwapWordLt_eq_interval n first second hgt).symm

end SymPlGH.Bridge
