module

public import SymPlGH.Paper.OrderEightSteps.ListsBase

/-!
# The three lists (Lemma 50.32 (ii)): the core `Z`

**Lemma 50.32 (ii).** A matrix with the core `Z` and with phases as in (Za), (Zb) or (Zc) of
Lemma 50.30 is equivalent to one of the 77 matrices, as the tables of the matrices with the core
`Z` (for (Za) and (Zb), and for (Zc)) say.

`tableRefZa α β c a b g`, `tableRefZb γ l α β c a b g` (rows `α β c` within the block `γ l`) and
`tableRefZc α β l c a b` are the entries of these tables, for `σ₀ = a x₀ + b x₁ + g x₀ x₁`, and for
(Zc) `σ₀ = (1 + l β) x₀ x₁ + a x₀ + b x₁`; the permutations are those of the tables of
permutations.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightSteps

open SymPlGH.Paper.OrderEightFamily SymPlGH.Paper.OrderEight

/-- The table for (Za), entry by entry. -/
def refListZa : List TableRef := [
   .rejected 3, .rejected 3, .rejected 3, .rejected 3, .rejected 3, .rejected 3, .rejected 3, .rejected 3,
   .rejected 4, .rejected 24, .rejected 4, .rejected 4, .rejected 24, .rejected 4, .rejected 24, .rejected 24,
   .rejected 28, .rejected 73, .rejected 28, .rejected 74, .rejected 28, .rejected 73, .rejected 28, .rejected 74,
   .rejected 34, .rejected 72, .rejected 38, .rejected 72, .rejected 45, .rejected 72, .rejected 38, .rejected 72,
   .rejected 3, .rejected 3, .rejected 3, .rejected 3, .rejected 3, .rejected 3, .rejected 3, .rejected 3,
   .rejected 24, .rejected 24, .rejected 24, .rejected 4, .rejected 4, .rejected 4, .rejected 4, .rejected 24,
   .rejected 74, .rejected 28, .rejected 73, .rejected 28, .rejected 74, .rejected 28, .rejected 73, .rejected 28,
   .rejected 72, .rejected 45, .rejected 72, .rejected 38, .rejected 72, .rejected 34, .rejected 72, .rejected 38]

/-- The permutations for (Za); `true` marks conjugation. -/
def permListZa : List (List (Fin 8) × Bool) := [
   ([0, 4, 2, 6, 1, 3, 7, 5], false), ([0, 4, 6, 2, 7, 1, 5, 3], true), ([2, 6, 0, 4, 3, 1, 5, 7], false), ([2, 6, 4, 0, 1, 7, 3, 5], true),
   ([0, 4, 2, 6, 5, 7, 3, 1], false), ([0, 4, 6, 2, 3, 5, 1, 7], true), ([2, 6, 0, 4, 7, 5, 1, 3], false), ([2, 6, 4, 0, 5, 3, 7, 1], true),
   ([0, 1, 2, 3, 5, 7, 6, 4], false), ([0, 1, 2, 5, 6, 4, 7, 3], false), ([2, 3, 0, 1, 7, 5, 4, 6], false), ([0, 3, 6, 5, 7, 1, 2, 4], true),
   ([2, 1, 4, 5, 0, 6, 3, 7], true), ([2, 1, 4, 7, 5, 3, 0, 6], true), ([0, 3, 6, 7, 2, 4, 1, 5], true), ([2, 3, 0, 7, 4, 6, 5, 1], false),
   ([0, 4, 1, 2, 6, 3, 5, 7], false), ([0, 4, 1, 2, 6, 7, 5, 3], false), ([1, 5, 6, 7, 3, 0, 2, 4], true), ([0, 4, 1, 2, 6, 7, 5, 3], true),
   ([0, 4, 5, 2, 6, 7, 1, 3], false), ([0, 4, 5, 2, 6, 3, 1, 7], false), ([1, 5, 2, 7, 3, 4, 6, 0], true), ([0, 4, 5, 2, 6, 3, 1, 7], true),
   ([0, 1, 5, 7, 2, 3, 4, 6], false), ([1, 2, 6, 0, 4, 3, 5, 7], true), ([0, 1, 5, 3, 2, 7, 4, 6], true), ([0, 1, 5, 7, 3, 6, 4, 2], false),
   ([0, 6, 3, 7, 5, 1, 4, 2], true), ([3, 0, 4, 2, 6, 1, 7, 5], true), ([1, 2, 6, 4, 7, 0, 5, 3], false), ([2, 3, 7, 5, 1, 4, 6, 0], false),
   ([1, 5, 3, 7, 4, 6, 2, 0], false), ([3, 7, 5, 1, 4, 2, 6, 0], true), ([3, 7, 1, 5, 6, 4, 0, 2], false), ([1, 5, 7, 3, 2, 4, 0, 6], true),
   ([1, 5, 3, 7, 0, 2, 6, 4], false), ([3, 7, 5, 1, 0, 6, 2, 4], true), ([3, 7, 1, 5, 2, 0, 4, 6], false), ([1, 5, 7, 3, 6, 0, 4, 2], true),
   ([3, 0, 5, 4, 1, 7, 2, 6], true), ([3, 2, 1, 6, 5, 7, 4, 0], false), ([1, 2, 7, 6, 3, 5, 0, 4], true), ([3, 0, 5, 6, 4, 2, 1, 7], true),
   ([1, 0, 3, 2, 4, 6, 7, 5], false), ([1, 2, 7, 4, 6, 0, 3, 5], true), ([3, 2, 1, 0, 6, 4, 5, 7], false), ([1, 0, 3, 4, 7, 5, 6, 2], false),
   ([0, 4, 3, 6, 2, 1, 7, 5], false), ([1, 5, 4, 3, 7, 6, 0, 2], false), ([0, 4, 7, 6, 2, 5, 3, 1], true), ([0, 4, 3, 6, 2, 5, 7, 1], true),
   ([0, 4, 7, 6, 2, 5, 3, 1], false), ([1, 5, 0, 3, 7, 2, 4, 6], false), ([0, 4, 3, 6, 2, 1, 7, 5], true), ([0, 4, 7, 6, 2, 1, 3, 5], true),
   ([3, 2, 6, 4, 0, 5, 7, 1], false), ([0, 2, 1, 5, 3, 7, 4, 6], false), ([2, 1, 5, 3, 7, 0, 6, 4], true), ([0, 3, 7, 5, 6, 1, 4, 2], false),
   ([1, 0, 4, 6, 2, 7, 5, 3], false), ([0, 3, 7, 1, 6, 5, 4, 2], true), ([0, 3, 7, 1, 5, 2, 4, 6], true), ([1, 0, 4, 2, 3, 6, 5, 7], true)]

/-- The table for (Zb), the blocks `γ l = 00, 01, 10, 11` in turn. -/
def refListZb : List TableRef := [
   .rejected 8, .rejected 8, .rejected 9, .rejected 9, .rejected 9, .rejected 9, .rejected 8, .rejected 8,
   .rejected 14, .rejected 13, .rejected 13, .rejected 14, .rejected 13, .rejected 14, .rejected 14, .rejected 13,
   .rejected 9, .rejected 9, .rejected 8, .rejected 8, .rejected 8, .rejected 8, .rejected 9, .rejected 9,
   .rejected 14, .rejected 13, .rejected 13, .rejected 14, .rejected 13, .rejected 14, .rejected 14, .rejected 13,
   .rejected 13, .rejected 13, .rejected 14, .rejected 14, .rejected 14, .rejected 14, .rejected 13, .rejected 13,
   .rejected 9, .rejected 8, .rejected 8, .rejected 9, .rejected 8, .rejected 9, .rejected 9, .rejected 8,
   .rejected 13, .rejected 13, .rejected 14, .rejected 14, .rejected 14, .rejected 14, .rejected 13, .rejected 13,
   .rejected 9, .rejected 8, .rejected 8, .rejected 9, .rejected 8, .rejected 9, .rejected 9, .rejected 8,
   .rejected 13, .rejected 14, .rejected 13, .rejected 14, .rejected 14, .rejected 13, .rejected 14, .rejected 13,
   .rejected 9, .rejected 9, .rejected 9, .rejected 9, .rejected 8, .rejected 8, .rejected 8, .rejected 8,
   .rejected 9, .rejected 8, .rejected 9, .rejected 8, .rejected 8, .rejected 9, .rejected 8, .rejected 9,
   .rejected 14, .rejected 14, .rejected 14, .rejected 14, .rejected 13, .rejected 13, .rejected 13, .rejected 13,
   .rejected 9, .rejected 8, .rejected 9, .rejected 8, .rejected 8, .rejected 9, .rejected 8, .rejected 9,
   .rejected 13, .rejected 13, .rejected 13, .rejected 13, .rejected 14, .rejected 14, .rejected 14, .rejected 14,
   .rejected 14, .rejected 13, .rejected 14, .rejected 13, .rejected 13, .rejected 14, .rejected 13, .rejected 14,
   .rejected 8, .rejected 8, .rejected 8, .rejected 8, .rejected 9, .rejected 9, .rejected 9, .rejected 9,
   .rejected 29, .rejected 21, .rejected 37, .rejected 21, .rejected 33, .rejected 21, .rejected 37, .rejected 21,
   .rejected 21, .rejected 37, .rejected 21, .rejected 33, .rejected 21, .rejected 37, .rejected 21, .rejected 29,
   .rejected 30, .rejected 41, .rejected 30, .rejected 22, .rejected 30, .rejected 23, .rejected 30, .rejected 22,
   .rejected 23, .rejected 30, .rejected 22, .rejected 30, .rejected 41, .rejected 30, .rejected 22, .rejected 30,
   .rejected 21, .rejected 29, .rejected 21, .rejected 37, .rejected 21, .rejected 33, .rejected 21, .rejected 37,
   .rejected 37, .rejected 21, .rejected 29, .rejected 21, .rejected 37, .rejected 21, .rejected 33, .rejected 21,
   .rejected 41, .rejected 30, .rejected 22, .rejected 30, .rejected 23, .rejected 30, .rejected 22, .rejected 30,
   .rejected 30, .rejected 41, .rejected 30, .rejected 22, .rejected 30, .rejected 23, .rejected 30, .rejected 22,
   .rejected 23, .rejected 30, .rejected 22, .rejected 30, .rejected 41, .rejected 30, .rejected 22, .rejected 30,
   .rejected 30, .rejected 22, .rejected 30, .rejected 23, .rejected 30, .rejected 22, .rejected 30, .rejected 41,
   .rejected 33, .rejected 21, .rejected 37, .rejected 21, .rejected 29, .rejected 21, .rejected 37, .rejected 21,
   .rejected 21, .rejected 33, .rejected 21, .rejected 37, .rejected 21, .rejected 29, .rejected 21, .rejected 37,
   .rejected 30, .rejected 41, .rejected 30, .rejected 22, .rejected 30, .rejected 23, .rejected 30, .rejected 22,
   .rejected 22, .rejected 30, .rejected 23, .rejected 30, .rejected 22, .rejected 30, .rejected 41, .rejected 30,
   .rejected 21, .rejected 29, .rejected 21, .rejected 37, .rejected 21, .rejected 33, .rejected 21, .rejected 37,
   .rejected 33, .rejected 21, .rejected 37, .rejected 21, .rejected 29, .rejected 21, .rejected 37, .rejected 21]

/-- The permutations for (Zb). -/
def permListZb : List (List (Fin 8) × Bool) := [
   ([0, 4, 2, 5, 1, 3, 6, 7], false), ([0, 4, 2, 1, 5, 7, 6, 3], false), ([0, 4, 6, 1, 5, 7, 2, 3], false), ([0, 4, 6, 5, 1, 3, 2, 7], false),
   ([4, 0, 2, 5, 1, 3, 6, 7], false), ([4, 0, 2, 1, 5, 7, 6, 3], false), ([4, 0, 6, 1, 5, 7, 2, 3], false), ([4, 0, 6, 5, 1, 3, 2, 7], false),
   ([2, 6, 4, 5, 3, 7, 1, 0], false), ([2, 6, 4, 5, 7, 3, 1, 0], true), ([6, 2, 0, 5, 7, 3, 1, 4], true), ([6, 2, 0, 5, 3, 7, 1, 4], false),
   ([2, 6, 4, 1, 3, 7, 5, 0], true), ([2, 6, 4, 1, 7, 3, 5, 0], false), ([6, 2, 0, 1, 7, 3, 5, 4], false), ([6, 2, 0, 1, 3, 7, 5, 4], true),
   ([3, 7, 5, 6, 2, 0, 1, 4], false), ([7, 3, 1, 6, 2, 0, 5, 4], false), ([3, 7, 1, 2, 6, 4, 5, 0], false), ([7, 3, 5, 2, 6, 4, 1, 0], false),
   ([7, 3, 5, 6, 2, 0, 1, 4], false), ([3, 7, 1, 6, 2, 0, 5, 4], false), ([7, 3, 1, 2, 6, 4, 5, 0], false), ([3, 7, 5, 2, 6, 4, 1, 0], false),
   ([5, 1, 3, 6, 0, 4, 2, 7], false), ([1, 5, 7, 2, 0, 4, 6, 3], true), ([1, 5, 7, 6, 4, 0, 2, 3], true), ([5, 1, 3, 2, 4, 0, 6, 7], false),
   ([5, 1, 3, 2, 0, 4, 6, 7], true), ([1, 5, 7, 6, 0, 4, 2, 3], false), ([1, 5, 7, 2, 4, 0, 6, 3], false), ([5, 1, 3, 6, 4, 0, 2, 7], true),
   ([4, 0, 2, 7, 5, 1, 3, 6], true), ([4, 0, 2, 3, 1, 5, 7, 6], true), ([0, 4, 6, 7, 1, 5, 3, 2], false), ([0, 4, 6, 3, 5, 1, 7, 2], false),
   ([4, 0, 2, 3, 5, 1, 7, 6], false), ([4, 0, 2, 7, 1, 5, 3, 6], false), ([0, 4, 6, 3, 1, 5, 7, 2], true), ([0, 4, 6, 7, 5, 1, 3, 2], true),
   ([2, 6, 4, 3, 7, 5, 0, 1], false), ([6, 2, 4, 7, 3, 1, 0, 5], false), ([2, 6, 0, 7, 3, 1, 4, 5], false), ([6, 2, 0, 3, 7, 5, 4, 1], false),
   ([6, 2, 4, 3, 7, 5, 0, 1], false), ([2, 6, 4, 7, 3, 1, 0, 5], false), ([6, 2, 0, 7, 3, 1, 4, 5], false), ([2, 6, 0, 3, 7, 5, 4, 1], false),
   ([3, 7, 5, 0, 2, 6, 4, 1], true), ([7, 3, 1, 0, 2, 6, 4, 5], true), ([7, 3, 1, 0, 6, 2, 4, 5], false), ([3, 7, 5, 0, 6, 2, 4, 1], false),
   ([3, 7, 5, 4, 2, 6, 0, 1], false), ([7, 3, 1, 4, 2, 6, 0, 5], false), ([7, 3, 1, 4, 6, 2, 0, 5], true), ([3, 7, 5, 4, 6, 2, 0, 1], true),
   ([5, 1, 3, 4, 0, 2, 7, 6], false), ([5, 1, 7, 4, 0, 2, 3, 6], false), ([5, 1, 7, 0, 4, 6, 3, 2], false), ([5, 1, 3, 0, 4, 6, 7, 2], false),
   ([1, 5, 3, 4, 0, 2, 7, 6], false), ([1, 5, 7, 4, 0, 2, 3, 6], false), ([1, 5, 7, 0, 4, 6, 3, 2], false), ([1, 5, 3, 0, 4, 6, 7, 2], false),
   ([0, 4, 2, 1, 7, 3, 5, 6], false), ([0, 4, 2, 1, 3, 7, 5, 6], true), ([4, 0, 6, 5, 3, 7, 1, 2], false), ([4, 0, 6, 5, 7, 3, 1, 2], true),
   ([0, 4, 2, 5, 7, 3, 1, 6], true), ([0, 4, 2, 5, 3, 7, 1, 6], false), ([4, 0, 6, 1, 3, 7, 5, 2], true), ([4, 0, 6, 1, 7, 3, 5, 2], false),
   ([6, 2, 4, 1, 5, 3, 0, 7], true), ([6, 2, 4, 5, 1, 7, 0, 3], true), ([2, 6, 0, 5, 1, 7, 4, 3], true), ([2, 6, 0, 1, 5, 3, 4, 7], true),
   ([2, 6, 4, 1, 5, 3, 0, 7], true), ([2, 6, 4, 5, 1, 7, 0, 3], true), ([6, 2, 0, 5, 1, 7, 4, 3], true), ([6, 2, 0, 1, 5, 3, 4, 7], true),
   ([1, 5, 3, 2, 6, 0, 7, 4], true), ([1, 5, 7, 2, 6, 0, 3, 4], true), ([5, 1, 7, 6, 2, 4, 3, 0], true), ([5, 1, 3, 6, 2, 4, 7, 0], true),
   ([5, 1, 3, 2, 6, 0, 7, 4], true), ([5, 1, 7, 2, 6, 0, 3, 4], true), ([1, 5, 7, 6, 2, 4, 3, 0], true), ([1, 5, 3, 6, 2, 4, 7, 0], true),
   ([7, 3, 5, 6, 4, 0, 2, 1], true), ([3, 7, 1, 6, 4, 0, 2, 5], true), ([3, 7, 1, 2, 0, 4, 6, 5], true), ([7, 3, 5, 2, 0, 4, 6, 1], true),
   ([7, 3, 5, 2, 4, 0, 6, 1], false), ([3, 7, 1, 2, 4, 0, 6, 5], false), ([3, 7, 1, 6, 0, 4, 2, 5], false), ([7, 3, 5, 6, 0, 4, 2, 1], false),
   ([0, 4, 2, 7, 3, 5, 6, 1], true), ([4, 0, 2, 3, 7, 1, 6, 5], true), ([4, 0, 6, 3, 7, 1, 2, 5], true), ([0, 4, 6, 7, 3, 5, 2, 1], true),
   ([4, 0, 2, 7, 3, 5, 6, 1], true), ([0, 4, 2, 3, 7, 1, 6, 5], true), ([0, 4, 6, 3, 7, 1, 2, 5], true), ([4, 0, 6, 7, 3, 5, 2, 1], true),
   ([6, 2, 4, 7, 1, 5, 3, 0], false), ([6, 2, 4, 3, 5, 1, 7, 0], false), ([2, 6, 0, 3, 5, 1, 7, 4], false), ([2, 6, 0, 7, 1, 5, 3, 4], false),
   ([6, 2, 4, 3, 1, 5, 7, 0], true), ([6, 2, 4, 7, 5, 1, 3, 0], true), ([2, 6, 0, 7, 5, 1, 3, 4], true), ([2, 6, 0, 3, 1, 5, 7, 4], true),
   ([1, 5, 3, 4, 6, 2, 0, 7], true), ([5, 1, 7, 0, 6, 2, 4, 3], false), ([5, 1, 7, 0, 2, 6, 4, 3], true), ([1, 5, 3, 4, 2, 6, 0, 7], false),
   ([1, 5, 3, 0, 6, 2, 4, 7], false), ([5, 1, 7, 4, 6, 2, 0, 3], true), ([5, 1, 7, 4, 2, 6, 0, 3], false), ([1, 5, 3, 0, 2, 6, 4, 7], true),
   ([3, 7, 5, 0, 4, 2, 1, 6], true), ([7, 3, 1, 0, 4, 2, 5, 6], true), ([7, 3, 1, 4, 0, 6, 5, 2], true), ([3, 7, 5, 4, 0, 6, 1, 2], true),
   ([7, 3, 5, 0, 4, 2, 1, 6], true), ([3, 7, 1, 0, 4, 2, 5, 6], true), ([3, 7, 1, 4, 0, 6, 5, 2], true), ([7, 3, 5, 4, 0, 6, 1, 2], true),
   ([0, 1, 2, 5, 3, 4, 7, 6], false), ([0, 1, 2, 7, 5, 4, 3, 6], false), ([0, 1, 7, 5, 6, 4, 2, 3], false), ([3, 0, 5, 2, 4, 7, 6, 1], true),
   ([2, 1, 7, 3, 4, 6, 0, 5], true), ([6, 3, 4, 5, 7, 2, 1, 0], false), ([1, 6, 4, 2, 3, 5, 7, 0], true), ([1, 6, 7, 4, 2, 5, 0, 3], true),
   ([5, 2, 3, 0, 6, 1, 4, 7], true), ([5, 2, 0, 6, 7, 1, 3, 4], true), ([2, 7, 0, 1, 3, 6, 5, 4], false), ([0, 7, 1, 5, 6, 4, 2, 3], true),
   ([7, 4, 1, 6, 0, 3, 2, 5], true), ([2, 7, 1, 3, 4, 6, 0, 5], false), ([4, 5, 6, 3, 1, 0, 7, 2], false), ([2, 7, 0, 3, 5, 6, 1, 4], false),
   ([7, 6, 5, 2, 4, 1, 0, 3], false), ([0, 1, 7, 5, 2, 4, 6, 3], false), ([2, 5, 4, 1, 3, 0, 7, 6], true), ([0, 3, 6, 1, 7, 2, 5, 4], true),
   ([1, 4, 3, 0, 6, 7, 2, 5], false), ([3, 2, 1, 4, 0, 7, 5, 6], false), ([0, 3, 6, 7, 5, 2, 1, 4], true), ([1, 4, 3, 2, 0, 7, 6, 5], false),
   ([0, 3, 6, 1, 5, 4, 2, 7], true), ([5, 0, 7, 4, 2, 3, 6, 1], false), ([3, 2, 1, 4, 6, 5, 0, 7], false), ([4, 7, 2, 3, 1, 6, 5, 0], true),
   ([3, 4, 6, 0, 5, 7, 1, 2], true), ([3, 2, 1, 6, 0, 5, 4, 7], false), ([4, 7, 2, 5, 3, 6, 1, 0], true), ([6, 1, 0, 5, 7, 4, 3, 2], true),
   ([0, 5, 2, 3, 1, 4, 7, 6], false), ([0, 5, 2, 1, 7, 4, 3, 6], false), ([7, 0, 1, 2, 4, 3, 6, 5], true), ([0, 5, 3, 1, 6, 4, 2, 7], false),
   ([6, 7, 4, 1, 3, 2, 5, 0], false), ([1, 0, 2, 6, 3, 5, 7, 4], false), ([5, 6, 3, 4, 2, 1, 0, 7], true), ([5, 6, 4, 2, 7, 1, 3, 0], true),
   ([2, 3, 5, 7, 4, 6, 0, 1], false), ([3, 4, 5, 6, 0, 7, 2, 1], true), ([1, 2, 7, 6, 4, 5, 0, 3], true), ([4, 1, 6, 7, 5, 0, 3, 2], false),
   ([1, 2, 0, 6, 3, 5, 7, 4], true), ([1, 2, 7, 0, 6, 5, 4, 3], true), ([0, 3, 5, 1, 6, 4, 2, 7], true), ([2, 3, 0, 5, 7, 6, 1, 4], false),
   ([0, 5, 3, 1, 2, 4, 6, 7], false), ([3, 6, 1, 2, 4, 5, 0, 7], false), ([0, 7, 6, 5, 3, 2, 1, 4], true), ([2, 1, 4, 5, 7, 0, 3, 6], true),
   ([1, 0, 3, 6, 2, 5, 7, 4], false), ([5, 4, 7, 0, 6, 3, 2, 1], false), ([3, 6, 1, 0, 2, 5, 4, 7], false), ([0, 7, 6, 3, 1, 2, 5, 4], true),
   ([7, 2, 5, 6, 0, 1, 4, 3], false), ([1, 6, 4, 2, 7, 5, 3, 0], true), ([6, 5, 0, 1, 3, 4, 7, 2], true), ([4, 3, 2, 1, 7, 6, 5, 0], true),
   ([1, 0, 3, 4, 2, 7, 6, 5], false), ([0, 7, 6, 5, 1, 4, 2, 3], true), ([4, 3, 2, 7, 5, 6, 1, 0], true), ([1, 0, 3, 6, 4, 7, 2, 5], false),
   ([0, 1, 2, 7, 3, 4, 6, 5], false), ([1, 6, 7, 2, 0, 3, 4, 5], true), ([2, 7, 0, 1, 3, 4, 5, 6], false), ([4, 5, 6, 1, 7, 2, 3, 0], false),
   ([1, 4, 2, 0, 3, 5, 7, 6], false), ([3, 0, 5, 4, 6, 1, 2, 7], true), ([1, 6, 7, 4, 2, 3, 0, 5], true), ([2, 7, 0, 3, 5, 4, 1, 6], false),
   ([0, 1, 2, 5, 3, 6, 7, 4], false), ([0, 1, 2, 7, 5, 6, 3, 4], false), ([5, 2, 3, 6, 4, 7, 0, 1], true), ([1, 6, 7, 4, 0, 5, 3, 2], true),
   ([6, 3, 4, 7, 1, 0, 5, 2], false), ([5, 2, 3, 0, 6, 7, 4, 1], true), ([7, 4, 1, 0, 2, 5, 6, 3], true), ([0, 7, 5, 3, 6, 4, 2, 1], true),
   ([0, 1, 3, 7, 2, 4, 6, 5], false), ([4, 7, 2, 5, 3, 0, 1, 6], true), ([4, 7, 5, 3, 6, 0, 2, 1], true), ([7, 6, 5, 0, 2, 3, 4, 1], false),
   ([1, 4, 3, 0, 6, 5, 2, 7], false), ([6, 1, 0, 3, 5, 2, 7, 4], true), ([1, 4, 2, 0, 7, 5, 3, 6], false), ([1, 4, 3, 2, 0, 5, 6, 7], false),
   ([0, 3, 6, 1, 7, 4, 5, 2], true), ([1, 2, 4, 0, 7, 5, 3, 6], true), ([3, 2, 1, 4, 6, 7, 0, 5], false), ([0, 3, 1, 7, 2, 4, 6, 5], true),
   ([2, 5, 4, 7, 1, 6, 3, 0], true), ([0, 3, 6, 7, 5, 4, 1, 2], true), ([5, 0, 7, 6, 4, 1, 2, 3], false), ([3, 2, 4, 6, 5, 7, 1, 0], false),
   ([7, 0, 1, 4, 6, 5, 2, 3], true), ([2, 5, 7, 1, 4, 6, 0, 3], true), ([2, 3, 0, 7, 1, 4, 5, 6], false), ([5, 6, 3, 4, 2, 7, 0, 1], true),
   ([5, 6, 3, 2, 0, 7, 4, 1], true), ([0, 5, 2, 3, 7, 4, 6, 1], false), ([4, 1, 6, 5, 3, 2, 7, 0], false), ([2, 3, 0, 5, 7, 4, 1, 6], false),
   ([0, 5, 2, 3, 1, 6, 7, 4], false), ([0, 5, 2, 1, 7, 6, 3, 4], false), ([2, 3, 0, 5, 1, 6, 4, 7], false), ([1, 2, 7, 6, 4, 3, 0, 5], true),
   ([1, 2, 7, 0, 6, 3, 4, 5], true), ([6, 7, 4, 3, 5, 0, 1, 2], false), ([0, 3, 1, 7, 6, 4, 2, 5], true), ([3, 4, 5, 0, 2, 1, 6, 7], true),
   ([6, 5, 0, 7, 1, 2, 3, 4], true), ([3, 6, 1, 2, 4, 7, 0, 5], false), ([5, 4, 7, 2, 0, 1, 6, 3], false), ([3, 6, 0, 2, 5, 7, 1, 4], false),
   ([4, 3, 2, 1, 7, 0, 5, 6], true), ([0, 5, 7, 3, 2, 4, 6, 1], false), ([3, 6, 1, 0, 2, 7, 4, 5], false), ([4, 3, 1, 7, 6, 0, 2, 5], true),
   ([3, 0, 6, 2, 5, 7, 1, 4], true), ([0, 7, 6, 5, 3, 4, 1, 2], true), ([0, 7, 5, 3, 2, 4, 6, 1], true), ([7, 2, 5, 4, 6, 3, 0, 1], false),
   ([0, 7, 6, 3, 1, 4, 5, 2], true), ([2, 1, 4, 3, 5, 6, 7, 0], true), ([1, 0, 6, 4, 7, 5, 3, 2], false), ([1, 0, 3, 6, 4, 5, 2, 7], false)]

/-- The table for (Zc), rows `α β l`, columns `c a b`. -/
def refListZc : List TableRef := [
   .rejected 31, .rejected 32, .rejected 32, .rejected 31, .rejected 32, .rejected 31, .rejected 31, .rejected 32,
   .rejected 31, .rejected 32, .rejected 32, .rejected 31, .rejected 31, .rejected 32, .rejected 32, .rejected 31,
   .rejected 31, .rejected 31, .rejected 32, .rejected 32, .rejected 32, .rejected 32, .rejected 31, .rejected 31,
   .rejected 32, .rejected 32, .rejected 31, .rejected 31, .rejected 32, .rejected 32, .rejected 31, .rejected 31,
   .rejected 31, .rejected 32, .rejected 32, .rejected 31, .rejected 31, .rejected 32, .rejected 32, .rejected 31,
   .rejected 32, .rejected 31, .rejected 31, .rejected 32, .rejected 31, .rejected 32, .rejected 32, .rejected 31,
   .rejected 31, .rejected 31, .rejected 32, .rejected 32, .rejected 31, .rejected 31, .rejected 32, .rejected 32,
   .rejected 31, .rejected 31, .rejected 32, .rejected 32, .rejected 32, .rejected 32, .rejected 31, .rejected 31]

/-- The permutations for (Zc). -/
def permListZc : List (List (Fin 8) × Bool) := [
   ([0, 1, 2, 5, 4, 6, 3, 7], false), ([3, 6, 4, 2, 0, 5, 1, 7], false), ([1, 4, 6, 0, 2, 7, 3, 5], false), ([2, 3, 0, 7, 6, 4, 1, 5], false),
   ([5, 0, 2, 4, 6, 3, 7, 1], false), ([6, 7, 4, 3, 2, 0, 5, 1], false), ([4, 5, 6, 1, 0, 2, 7, 3], false), ([7, 2, 0, 6, 4, 1, 5, 3], false),
   ([3, 6, 1, 2, 7, 5, 4, 0], false), ([4, 5, 7, 1, 3, 2, 6, 0], false), ([6, 7, 5, 3, 1, 0, 4, 2], false), ([1, 4, 3, 0, 5, 7, 6, 2], false),
   ([7, 2, 5, 6, 3, 1, 0, 4], false), ([0, 1, 3, 5, 7, 6, 2, 4], false), ([2, 3, 1, 7, 5, 4, 0, 6], false), ([5, 0, 7, 4, 1, 3, 2, 6], false),
   ([4, 3, 2, 7, 0, 6, 5, 1], true), ([2, 5, 4, 1, 6, 0, 3, 7], true), ([3, 0, 6, 4, 2, 1, 5, 7], true), ([5, 6, 0, 2, 4, 7, 3, 1], true),
   ([1, 2, 4, 6, 0, 3, 7, 5], true), ([7, 4, 2, 0, 6, 5, 1, 3], true), ([6, 1, 0, 5, 2, 4, 7, 3], true), ([0, 7, 6, 3, 4, 2, 1, 5], true),
   ([6, 1, 7, 5, 3, 4, 0, 2], true), ([0, 7, 1, 3, 5, 2, 6, 4], true), ([5, 6, 3, 2, 1, 7, 0, 4], true), ([3, 0, 5, 4, 7, 1, 6, 2], true),
   ([4, 3, 5, 7, 1, 6, 2, 0], true), ([2, 5, 3, 1, 7, 0, 4, 6], true), ([7, 4, 1, 0, 3, 5, 2, 6], true), ([1, 2, 7, 6, 5, 3, 4, 0], true),
   ([0, 5, 2, 1, 4, 6, 7, 3], false), ([7, 6, 4, 2, 0, 1, 5, 3], false), ([5, 4, 6, 0, 2, 3, 7, 1], false), ([2, 7, 0, 3, 6, 4, 5, 1], false),
   ([4, 1, 6, 5, 0, 2, 3, 7], false), ([3, 2, 0, 6, 4, 5, 1, 7], false), ([1, 0, 2, 4, 6, 7, 3, 5], false), ([6, 3, 4, 7, 2, 0, 1, 5], false),
   ([6, 3, 1, 7, 5, 0, 4, 2], false), ([5, 4, 7, 0, 1, 3, 6, 2], false), ([7, 6, 5, 2, 3, 1, 4, 0], false), ([4, 1, 3, 5, 7, 2, 6, 0], false),
   ([3, 2, 1, 6, 7, 5, 0, 4], false), ([0, 5, 7, 1, 3, 6, 2, 4], false), ([2, 7, 5, 3, 1, 4, 0, 6], false), ([1, 0, 3, 4, 5, 7, 2, 6], false),
   ([4, 7, 2, 3, 0, 6, 1, 5], true), ([2, 1, 4, 5, 6, 0, 7, 3], true), ([7, 0, 6, 4, 2, 5, 1, 3], true), ([1, 6, 0, 2, 4, 3, 7, 5], true),
   ([6, 5, 0, 1, 2, 4, 3, 7], true), ([0, 3, 6, 7, 4, 2, 5, 1], true), ([5, 2, 4, 6, 0, 7, 3, 1], true), ([3, 4, 2, 0, 6, 1, 5, 7], true),
   ([1, 6, 7, 2, 5, 3, 0, 4], true), ([7, 0, 1, 4, 3, 5, 6, 2], true), ([6, 5, 3, 1, 7, 4, 0, 2], true), ([0, 3, 5, 7, 1, 2, 6, 4], true),
   ([4, 7, 1, 3, 5, 6, 2, 0], true), ([2, 1, 7, 5, 3, 0, 4, 6], true), ([3, 4, 5, 0, 7, 1, 2, 6], true), ([5, 2, 3, 6, 1, 7, 4, 0], true)]

def code3 (u v w : ZMod 2) : ℕ := u.val * 4 + v.val * 2 + w.val

def placeZa (α β c a b g : ZMod 2) : ℕ := code3 α β c * 8 + code3 a b g
def placeZb (γ l α β c a b g : ZMod 2) : ℕ := (γ.val * 2 + l.val) * 64 + code3 α β c * 8 + code3 a b g
def placeZc (α β l c a b : ZMod 2) : ℕ := code3 α β l * 8 + code3 c a b

def tableRefZa (α β c a b g : ZMod 2) : TableRef := refListZa.getD (placeZa α β c a b g) default
def tableRefZb (γ l α β c a b g : ZMod 2) : TableRef :=
  refListZb.getD (placeZb γ l α β c a b g) default
def tableRefZc (α β l c a b : ZMod 2) : TableRef := refListZc.getD (placeZc α β l c a b) default

def deltaZa (α β c a b g : ZMod 2) (x : Fin 8) : ZMod 4 :=
  phaseExp (α * xb x 0 + β * xb x 1) (xb x 0 * xb x 2 + c * xb x 2 + sigmaZero a b g (xb x 0) (xb x 1))

def deltaZb (γ l α β c a b g : ZMod 2) (x : Fin 8) : ZMod 4 :=
  phaseExp (xb x 0 * xb x 1 + α * xb x 0 + β * xb x 1 + γ * xb x 2)
    (xb x 1 * xb x 2 + l * xb x 0 * xb x 2 + c * xb x 2 + sigmaZero a b g (xb x 0) (xb x 1))

def deltaZc (α β l c a b : ZMod 2) (x : Fin 8) : ZMod 4 :=
  phaseExp (α * xb x 0 + β * xb x 1 + xb x 2)
    (l * xb x 0 * xb x 2 + c * xb x 2 + sigmaZero a b (1 + l * β) (xb x 0) (xb x 1))

def witnessZa (α β c a b g : ZMod 2) : Witness 8 :=
  ⟨List.ofFn (deltaZa α β c a b g), (tableRefZa α β c a b g).word,
    (permListZa.getD (placeZa α β c a b g) default).1, (permListZa.getD (placeZa α β c a b g) default).2⟩

def witnessZb (γ l α β c a b g : ZMod 2) : Witness 8 :=
  ⟨List.ofFn (deltaZb γ l α β c a b g), (tableRefZb γ l α β c a b g).word,
    (permListZb.getD (placeZb γ l α β c a b g) default).1,
    (permListZb.getD (placeZb γ l α β c a b g) default).2⟩

def witnessZc (α β l c a b : ZMod 2) : Witness 8 :=
  ⟨List.ofFn (deltaZc α β l c a b), (tableRefZc α β l c a b).word,
    (permListZc.getD (placeZc α β l c a b) default).1, (permListZc.getD (placeZc α β l c a b) default).2⟩

theorem witnessZa_valid : ∀ α β c a b g : ZMod 2,
    (witnessZa α β c a b g).Valid (coreKx [1, 0, 2, 2, 0, 0] 8 8) := by
  decide +kernel

theorem witnessZb_valid : ∀ γ l α β c a b g : ZMod 2,
    (witnessZb γ l α β c a b g).Valid (coreKx [1, 0, 2, 2, 0, 0] 8 8) := by
  decide +kernel

theorem witnessZc_valid : ∀ α β l c a b : ZMod 2,
    (witnessZc α β l c a b).Valid (coreKx [1, 0, 2, 2, 0, 0] 8 8) := by
  decide +kernel

theorem tableRefZ_rejected :
    (∀ α β c a b g : ZMod 2, (tableRefZa α β c a b g).IsRejected ∧ (tableRefZa α β c a b g).order = 8) ∧
    (∀ γ l α β c a b g : ZMod 2,
      (tableRefZb γ l α β c a b g).IsRejected ∧ (tableRefZb γ l α β c a b g).order = 8) ∧
    (∀ α β l c a b : ZMod 2, (tableRefZc α β l c a b).IsRejected ∧ (tableRefZc α β l c a b).order = 8) := by
  decide +kernel

section Lemma

variable {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}

/-- **The three lists, (ii)** (Lemma 50.32 (ii)). Let `M` be a matrix of the lemma
(`M(o, o) = 1`) with the core `Z`, its colours labelled by `σ`, with the phases
`θ x = M(σ x, o)`. If the phases are of the form (Za), (Zb) or (Zc) of Lemma 50.30 for bits and a
function `σ₀` with `σ₀(0) = 0`, then `M` is equivalent to the matrix that the table names at that
entry, `σ₀` being `a x₀ + b x₁ + g x₀ x₁`; each of these is one of the 77 matrices. -/
theorem lists_Z (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) (σ : Fin 8 ≃ C)
    (hσ : σ 0 = o) (hK : IsLabelledCore M o σ (canonicalCore [1, 0, 2, 2, 0, 0] 8 8)) :
    (∀ (α β c : ZMod 2) (σ₀ : ZMod 2 → ZMod 2 → ZMod 2), σ₀ 0 0 = 0 →
      FormZa (fun x => M (σ x) o) α β c σ₀ →
      EquivalentHere M (wordMatrix 8
        (tableRefZa α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1)).word)) ∧
    (∀ (α β γ l c : ZMod 2) (σ₀ : ZMod 2 → ZMod 2 → ZMod 2), σ₀ 0 0 = 0 →
      FormZb (fun x => M (σ x) o) α β γ l c σ₀ →
      EquivalentHere M (wordMatrix 8
        (tableRefZb γ l α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1)).word)) ∧
    (∀ (α β l c : ZMod 2) (σ₀ : ZMod 2 → ZMod 2 → ZMod 2), σ₀ 0 0 = 0 →
      FormZc (fun x => M (σ x) o) α β l c σ₀ →
      EquivalentHere M (wordMatrix 8 (tableRefZc α β l c (σ₀ 1 0) (σ₀ 0 1)).word)) := by
  refine ⟨fun α β c σ₀ h0 hF => ?_, fun α β γ l c σ₀ h0 hF => ?_, fun α β l c σ₀ h0 hF => ?_⟩
  · have hs := sigmaZero_of σ₀ h0
    refine equivalentHere_of_witness hM h00 hσ hK
      (w := witnessZa α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1))
      (fun x => ?_) rfl (witnessZa_valid _ _ _ _ _ _)
    refine (hF x).trans ?_
    rw [phaseOf_eq_cpow, deltaZa, ← hs]
  · have hs := sigmaZero_of σ₀ h0
    refine equivalentHere_of_witness hM h00 hσ hK
      (w := witnessZb γ l α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1))
      (fun x => ?_) rfl (witnessZb_valid _ _ _ _ _ _ _ _)
    refine (hF x).trans ?_
    rw [phaseOf_eq_cpow, deltaZb, ← hs]
  · obtain ⟨hcoef, hF⟩ := hF
    have hs := sigmaZero_of σ₀ h0
    rw [hcoef] at hs
    refine equivalentHere_of_witness hM h00 hσ hK
      (w := witnessZc α β l c (σ₀ 1 0) (σ₀ 0 1))
      (fun x => ?_) rfl (witnessZc_valid _ _ _ _ _ _)
    refine (hF x).trans ?_
    rw [phaseOf_eq_cpow, deltaZc, ← hs]

/-- Lemma 50.32 (ii), in words: the matrix is equivalent to one of the 77 matrices. -/
theorem lists_Z_mem (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) (σ : Fin 8 ≃ C)
    (hσ : σ 0 = o) (hK : IsLabelledCore M o σ (canonicalCore [1, 0, 2, 2, 0, 0] 8 8))
    (h : ∃ α β γ l c : ZMod 2, ∃ σ₀ : ZMod 2 → ZMod 2 → ZMod 2, σ₀ 0 0 = 0 ∧
      (FormZa (fun x => M (σ x) o) α β c σ₀ ∨ FormZb (fun x => M (σ x) o) α β γ l c σ₀ ∨
        FormZc (fun x => M (σ x) o) α β l c σ₀)) :
    ∃ r ∈ rejectedOrbits, r.1 = 8 ∧ EquivalentHere M (wordMatrix 8 r.2) := by
  obtain ⟨ha, hb, hc⟩ := lists_Z hM h00 σ hσ hK
  obtain ⟨ra, rb, rc⟩ := tableRefZ_rejected
  obtain ⟨α, β, γ, l, c, σ₀, h0, hF | hF | hF⟩ := h
  · exact ⟨_, TableRef.mem_of_isRejected (ra _ _ _ _ _ _).1, (ra _ _ _ _ _ _).2, ha α β c σ₀ h0 hF⟩
  · exact ⟨_, TableRef.mem_of_isRejected (rb _ _ _ _ _ _ _ _).1, (rb _ _ _ _ _ _ _ _).2,
      hb α β γ l c σ₀ h0 hF⟩
  · exact ⟨_, TableRef.mem_of_isRejected (rc _ _ _ _ _ _).1, (rc _ _ _ _ _ _).2, hc α β l c σ₀ h0 hF⟩

end Lemma

end SymPlGH.Paper.OrderEightSteps
