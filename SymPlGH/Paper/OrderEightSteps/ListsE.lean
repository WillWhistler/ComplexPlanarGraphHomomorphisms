module

public import SymPlGH.Paper.OrderEightSteps.ListsBase

/-!
# The three lists (Lemma 50.32 (i)): the cores `E_j`

**Lemma 50.32 (i).** A matrix with a core `E_j` and with phases as in (PE) of Lemma 50.31 is
equivalent to one of the matrices `I` to `V` or to one of the 77 matrices, as the table of the
matrices with a core `E_j` and the phases (PE) says.

`tableRefE j α β c a b g` is the entry of that table at the core `E_j`, the row `α β c` and the
column `a b g`, for `σ₀ = a x₀ + b x₁ + g x₀ x₁`; `tablePermE` is the entry of the table of
permutations. The proof forms, for each entry, the matrix with the core `E_j` and the phases named
and checks that the permutation, with conjugation if marked, carries it to the matrix of the entry.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightSteps

open SymPlGH.Paper.OrderEightFamily SymPlGH.Paper.OrderEight

/-- The table of the matrices with a core `E_j` and the phases (PE), entry by entry. -/
def refListE : List TableRef := [
   .rejected 47, .rejected 46, .rejected 47, .rejected 46, .rejected 47, .rejected 46, .rejected 47, .rejected 46,
   .rejected 63, .rejected 17, .rejected 63, .rejected 17, .rejected 63, .rejected 44, .rejected 63, .rejected 44,
   .rejected 15, .rejected 64, .rejected 15, .rejected 64, .rejected 15, .rejected 64, .rejected 15, .rejected 64,
   .rejected 50, .rejected 52, .rejected 50, .rejected 50, .rejected 52, .rejected 50, .rejected 52, .rejected 52,
   .rejected 47, .rejected 46, .rejected 47, .rejected 46, .rejected 47, .rejected 46, .rejected 47, .rejected 46,
   .rejected 17, .rejected 63, .rejected 44, .rejected 63, .rejected 44, .rejected 63, .rejected 17, .rejected 63,
   .rejected 43, .rejected 68, .rejected 43, .rejected 68, .rejected 43, .rejected 68, .rejected 43, .rejected 68,
   .rejected 54, .rejected 54, .rejected 54, .rejected 54, .rejected 54, .rejected 54, .rejected 54, .rejected 54,
   .rejected 6, .rejected 6, .rejected 6, .rejected 6, .rejected 6, .rejected 6, .rejected 6, .rejected 6,
   .rejected 71, .family 4, .rejected 71, .family 3, .rejected 71, .family 5, .rejected 71, .family 3,
   .rejected 69, .family 2, .rejected 70, .family 1, .rejected 69, .family 2, .rejected 70, .family 1,
   .rejected 10, .rejected 39, .rejected 10, .rejected 10, .rejected 39, .rejected 10, .rejected 39, .rejected 39,
   .rejected 6, .rejected 6, .rejected 6, .rejected 6, .rejected 6, .rejected 6, .rejected 6, .rejected 6,
   .family 3, .rejected 71, .family 5, .rejected 71, .family 3, .rejected 71, .family 4, .rejected 71,
   .rejected 69, .family 1, .rejected 70, .family 2, .rejected 69, .family 1, .rejected 70, .family 2,
   .rejected 39, .rejected 10, .rejected 39, .rejected 39, .rejected 10, .rejected 39, .rejected 10, .rejected 10,
   .rejected 48, .rejected 49, .rejected 48, .rejected 49, .rejected 48, .rejected 49, .rejected 48, .rejected 49,
   .rejected 66, .rejected 18, .rejected 66, .rejected 18, .rejected 66, .rejected 18, .rejected 66, .rejected 18,
   .rejected 16, .rejected 65, .rejected 16, .rejected 65, .rejected 16, .rejected 65, .rejected 16, .rejected 65,
   .rejected 51, .rejected 51, .rejected 51, .rejected 51, .rejected 51, .rejected 51, .rejected 51, .rejected 51,
   .rejected 48, .rejected 49, .rejected 48, .rejected 49, .rejected 48, .rejected 49, .rejected 48, .rejected 49,
   .rejected 18, .rejected 66, .rejected 18, .rejected 66, .rejected 18, .rejected 66, .rejected 18, .rejected 66,
   .rejected 42, .rejected 67, .rejected 42, .rejected 67, .rejected 42, .rejected 67, .rejected 42, .rejected 67,
   .rejected 53, .rejected 53, .rejected 53, .rejected 53, .rejected 53, .rejected 53, .rejected 53, .rejected 53,
   .rejected 6, .rejected 6, .rejected 6, .rejected 6, .rejected 6, .rejected 6, .rejected 6, .rejected 6,
   .rejected 71, .family 3, .rejected 71, .family 4, .rejected 71, .family 3, .rejected 71, .family 5,
   .rejected 70, .family 1, .rejected 69, .family 2, .rejected 70, .family 1, .rejected 69, .family 2,
   .rejected 10, .rejected 39, .rejected 10, .rejected 10, .rejected 39, .rejected 10, .rejected 39, .rejected 39,
   .rejected 6, .rejected 6, .rejected 6, .rejected 6, .rejected 6, .rejected 6, .rejected 6, .rejected 6,
   .family 4, .rejected 71, .family 3, .rejected 71, .family 5, .rejected 71, .family 3, .rejected 71,
   .rejected 70, .family 2, .rejected 69, .family 1, .rejected 70, .family 2, .rejected 69, .family 1,
   .rejected 10, .rejected 39, .rejected 10, .rejected 10, .rejected 39, .rejected 10, .rejected 39, .rejected 39]

/-- The table of permutations for the cores `E_j`, entry by entry; `true` marks conjugation. -/
def permListE : List (List (Fin 8) × Bool) := [
   ([0, 4, 2, 6, 1, 3, 5, 7], false), ([0, 4, 2, 6, 1, 7, 5, 3], false), ([1, 5, 3, 7, 0, 2, 4, 6], true), ([2, 6, 0, 4, 3, 5, 7, 1], true),
   ([0, 4, 2, 6, 5, 7, 1, 3], false), ([0, 4, 2, 6, 5, 3, 1, 7], false), ([1, 5, 3, 7, 4, 6, 0, 2], true), ([2, 6, 0, 4, 7, 1, 3, 5], true),
   ([0, 1, 2, 5, 7, 3, 4, 6], false), ([0, 1, 5, 2, 3, 7, 4, 6], true), ([0, 1, 6, 5, 3, 7, 4, 2], true), ([0, 1, 5, 6, 7, 3, 4, 2], false),
   ([2, 3, 4, 7, 1, 5, 6, 0], false), ([0, 2, 3, 7, 6, 4, 1, 5], false), ([2, 3, 0, 7, 5, 1, 6, 4], true), ([0, 6, 3, 7, 2, 4, 5, 1], true),
   ([0, 1, 3, 4, 6, 2, 5, 7], false), ([0, 4, 1, 7, 6, 2, 5, 3], false), ([0, 1, 7, 4, 2, 6, 5, 3], true), ([0, 4, 1, 3, 2, 6, 5, 7], true),
   ([0, 5, 7, 4, 6, 2, 1, 3], false), ([0, 4, 3, 5, 2, 6, 7, 1], false), ([0, 3, 5, 4, 6, 2, 7, 1], true), ([0, 4, 5, 7, 2, 6, 1, 3], true),
   ([0, 3, 1, 7, 5, 2, 4, 6], false), ([0, 1, 5, 2, 4, 7, 3, 6], false), ([1, 2, 0, 6, 4, 3, 5, 7], true), ([0, 1, 3, 5, 7, 6, 4, 2], false),
   ([1, 2, 6, 3, 5, 0, 4, 7], false), ([2, 3, 1, 7, 5, 4, 6, 0], true), ([0, 3, 7, 2, 4, 1, 5, 6], true), ([2, 3, 7, 0, 6, 5, 1, 4], true),
   ([0, 4, 2, 6, 3, 5, 7, 1], true), ([0, 4, 2, 6, 7, 5, 3, 1], true), ([2, 6, 0, 4, 5, 3, 1, 7], false), ([1, 5, 3, 7, 6, 4, 2, 0], false),
   ([0, 4, 2, 6, 7, 1, 3, 5], true), ([0, 4, 2, 6, 3, 1, 7, 5], true), ([2, 6, 0, 4, 1, 7, 5, 3], false), ([1, 5, 3, 7, 2, 0, 6, 4], false),
   ([0, 3, 7, 2, 5, 1, 4, 6], false), ([1, 2, 7, 6, 4, 0, 5, 3], true), ([0, 6, 1, 5, 2, 4, 3, 7], false), ([0, 3, 6, 7, 5, 1, 4, 2], false),
   ([0, 2, 1, 5, 6, 4, 7, 3], true), ([0, 3, 2, 7, 1, 5, 4, 6], true), ([0, 3, 7, 6, 1, 5, 4, 2], true), ([1, 2, 3, 6, 0, 4, 5, 7], false),
   ([0, 4, 2, 6, 3, 1, 5, 7], false), ([0, 4, 2, 6, 7, 1, 5, 3], false), ([0, 4, 2, 6, 5, 3, 7, 1], true), ([0, 4, 2, 6, 5, 7, 3, 1], true),
   ([0, 4, 2, 6, 7, 5, 1, 3], false), ([0, 4, 2, 6, 3, 5, 1, 7], false), ([0, 4, 2, 6, 1, 7, 3, 5], true), ([0, 4, 2, 6, 1, 3, 7, 5], true),
   ([0, 2, 3, 7, 5, 1, 4, 6], false), ([2, 4, 3, 7, 5, 1, 6, 0], true), ([1, 3, 2, 6, 4, 0, 5, 7], true), ([0, 6, 1, 5, 7, 3, 4, 2], false),
   ([0, 6, 3, 7, 1, 5, 4, 2], true), ([2, 0, 3, 7, 1, 5, 6, 4], false), ([1, 7, 2, 6, 0, 4, 5, 3], false), ([0, 2, 1, 5, 3, 7, 4, 6], true),
   ([3, 7, 5, 1, 4, 2, 0, 6], false), ([0, 4, 2, 6, 1, 7, 5, 3], false), ([1, 5, 3, 7, 6, 4, 2, 0], false), ([2, 6, 4, 0, 3, 1, 7, 5], false),
   ([3, 7, 5, 1, 0, 6, 4, 2], false), ([0, 4, 2, 6, 5, 3, 1, 7], false), ([1, 5, 3, 7, 2, 0, 6, 4], false), ([2, 6, 4, 0, 7, 5, 3, 1], false),
   ([0, 1, 2, 5, 7, 3, 4, 6], false), ([0, 2, 1, 5, 7, 3, 6, 4], true), ([3, 0, 5, 4, 6, 2, 7, 1], false), ([0, 1, 5, 6, 7, 3, 4, 2], false),
   ([2, 3, 4, 7, 1, 5, 6, 0], false), ([0, 2, 3, 7, 6, 4, 1, 5], false), ([1, 2, 3, 6, 0, 4, 5, 7], false), ([1, 2, 6, 7, 0, 4, 5, 3], false),
   ([0, 4, 1, 3, 6, 2, 5, 7], false), ([0, 4, 1, 7, 6, 2, 3, 5], false), ([0, 4, 1, 7, 2, 6, 3, 5], true), ([0, 4, 1, 3, 2, 6, 7, 5], true),
   ([0, 4, 5, 7, 6, 2, 1, 3], false), ([0, 4, 3, 5, 2, 6, 1, 7], false), ([0, 4, 3, 5, 6, 2, 1, 7], true), ([0, 4, 5, 7, 2, 6, 3, 1], true),
   ([0, 3, 5, 1, 7, 2, 4, 6], false), ([0, 1, 5, 2, 4, 3, 7, 6], false), ([2, 1, 3, 7, 5, 4, 6, 0], false), ([0, 1, 7, 3, 5, 6, 4, 2], false),
   ([2, 1, 5, 0, 6, 7, 3, 4], false), ([2, 3, 1, 5, 7, 0, 6, 4], false), ([0, 3, 7, 6, 4, 1, 5, 2], false), ([2, 3, 7, 4, 6, 5, 1, 0], false),
   ([1, 5, 7, 3, 4, 6, 0, 2], false), ([0, 4, 6, 2, 7, 1, 3, 5], false), ([3, 7, 1, 5, 6, 0, 2, 4], false), ([2, 6, 0, 4, 5, 7, 1, 3], false),
   ([1, 5, 7, 3, 0, 2, 4, 6], false), ([0, 4, 6, 2, 3, 5, 7, 1], false), ([3, 7, 1, 5, 2, 4, 6, 0], false), ([2, 6, 0, 4, 1, 3, 5, 7], false),
   ([0, 3, 7, 2, 5, 1, 4, 6], false), ([3, 2, 1, 6, 4, 0, 7, 5], false), ([0, 6, 1, 5, 2, 4, 3, 7], false), ([0, 3, 6, 7, 5, 1, 4, 2], false),
   ([1, 0, 4, 3, 2, 6, 5, 7], false), ([1, 0, 7, 4, 2, 6, 5, 3], false), ([0, 6, 3, 7, 5, 1, 2, 4], true), ([2, 1, 0, 5, 3, 7, 6, 4], false),
   ([1, 5, 2, 4, 7, 3, 6, 0], false), ([1, 5, 2, 4, 3, 7, 0, 6], true), ([1, 5, 4, 6, 7, 3, 2, 0], true), ([1, 5, 4, 6, 3, 7, 2, 0], false),
   ([1, 5, 0, 6, 3, 7, 4, 2], false), ([1, 5, 0, 6, 7, 3, 2, 4], true), ([1, 5, 0, 2, 7, 3, 6, 4], true), ([1, 5, 0, 2, 3, 7, 6, 4], false),
   ([1, 2, 6, 3, 5, 4, 0, 7], false), ([3, 2, 4, 0, 6, 5, 7, 1], false), ([3, 0, 4, 5, 7, 2, 6, 1], false), ([3, 2, 6, 1, 7, 0, 4, 5], false),
   ([3, 0, 6, 2, 4, 1, 7, 5], false), ([1, 0, 4, 7, 5, 6, 2, 3], false), ([1, 2, 0, 4, 6, 7, 5, 3], false), ([1, 0, 2, 6, 4, 3, 5, 7], false),
   ([0, 4, 2, 6, 1, 3, 5, 7], false), ([0, 4, 2, 6, 1, 7, 5, 3], false), ([1, 5, 3, 7, 4, 6, 0, 2], true), ([2, 6, 0, 4, 3, 5, 7, 1], true),
   ([0, 4, 2, 6, 5, 7, 1, 3], false), ([0, 4, 2, 6, 5, 3, 1, 7], false), ([1, 5, 3, 7, 0, 2, 4, 6], true), ([2, 6, 0, 4, 7, 1, 3, 5], true),
   ([0, 1, 5, 2, 3, 7, 4, 6], false), ([0, 1, 5, 2, 7, 3, 4, 6], true), ([0, 1, 5, 6, 7, 3, 4, 2], true), ([0, 1, 5, 6, 3, 7, 4, 2], false),
   ([1, 0, 4, 7, 6, 2, 5, 3], false), ([1, 0, 4, 3, 6, 2, 5, 7], false), ([1, 0, 4, 3, 2, 6, 5, 7], true), ([1, 0, 4, 7, 2, 6, 5, 3], true),
   ([0, 4, 1, 3, 6, 2, 5, 7], false), ([0, 4, 1, 7, 6, 2, 3, 5], false), ([0, 4, 1, 7, 2, 6, 5, 3], true), ([0, 4, 1, 3, 2, 6, 7, 5], true),
   ([0, 4, 5, 7, 6, 2, 1, 3], false), ([0, 4, 3, 5, 2, 6, 1, 7], false), ([0, 4, 3, 5, 6, 2, 7, 1], true), ([0, 4, 5, 7, 2, 6, 3, 1], true),
   ([0, 3, 7, 1, 5, 6, 4, 2], true), ([3, 2, 6, 0, 4, 1, 7, 5], true), ([2, 1, 5, 3, 7, 4, 6, 0], false), ([0, 1, 5, 3, 7, 2, 4, 6], true),
   ([3, 0, 4, 2, 6, 5, 7, 1], true), ([2, 3, 7, 1, 5, 0, 6, 4], false), ([1, 2, 6, 0, 4, 7, 5, 3], false), ([1, 0, 4, 2, 6, 3, 5, 7], false),
   ([0, 4, 2, 6, 3, 5, 7, 1], true), ([0, 4, 2, 6, 7, 5, 3, 1], true), ([2, 6, 0, 4, 5, 3, 1, 7], false), ([1, 5, 3, 7, 2, 0, 6, 4], false),
   ([0, 4, 2, 6, 7, 1, 3, 5], true), ([0, 4, 2, 6, 3, 1, 7, 5], true), ([2, 6, 0, 4, 1, 7, 5, 3], false), ([1, 5, 3, 7, 6, 4, 2, 0], false),
   ([0, 3, 7, 2, 1, 5, 4, 6], false), ([2, 1, 5, 4, 3, 7, 6, 0], true), ([1, 2, 6, 7, 4, 0, 5, 3], false), ([0, 3, 7, 6, 1, 5, 4, 2], false),
   ([1, 2, 6, 3, 0, 4, 5, 7], true), ([0, 3, 7, 2, 5, 1, 4, 6], true), ([0, 3, 7, 6, 5, 1, 4, 2], true), ([2, 1, 5, 0, 7, 3, 6, 4], false),
   ([0, 4, 2, 6, 3, 1, 5, 7], false), ([0, 4, 2, 6, 7, 1, 5, 3], false), ([0, 4, 2, 6, 5, 3, 7, 1], true), ([0, 4, 2, 6, 5, 7, 3, 1], true),
   ([0, 4, 2, 6, 7, 5, 1, 3], false), ([0, 4, 2, 6, 3, 5, 1, 7], false), ([0, 4, 2, 6, 1, 7, 3, 5], true), ([0, 4, 2, 6, 1, 3, 7, 5], true),
   ([0, 3, 2, 1, 7, 5, 4, 6], false), ([2, 3, 4, 1, 7, 5, 6, 0], true), ([1, 2, 7, 4, 6, 0, 5, 3], false), ([0, 1, 6, 3, 5, 7, 4, 2], false),
   ([0, 3, 6, 5, 7, 1, 4, 2], true), ([2, 3, 0, 5, 7, 1, 6, 4], false), ([1, 2, 3, 0, 6, 4, 5, 7], true), ([0, 1, 2, 7, 5, 3, 4, 6], true),
   ([3, 7, 1, 5, 0, 2, 4, 6], true), ([0, 4, 6, 2, 1, 3, 5, 7], true), ([1, 5, 7, 3, 2, 4, 6, 0], true), ([2, 6, 0, 4, 3, 5, 7, 1], true),
   ([3, 7, 1, 5, 4, 6, 0, 2], true), ([0, 4, 6, 2, 5, 7, 1, 3], true), ([1, 5, 7, 3, 6, 0, 2, 4], true), ([2, 6, 0, 4, 7, 1, 3, 5], true),
   ([3, 0, 1, 4, 2, 6, 7, 5], true), ([0, 1, 5, 2, 3, 7, 4, 6], true), ([0, 1, 6, 5, 3, 7, 4, 2], true), ([0, 6, 1, 5, 3, 7, 2, 4], false),
   ([1, 2, 7, 6, 4, 0, 5, 3], true), ([1, 2, 6, 3, 4, 0, 5, 7], true), ([2, 3, 0, 7, 5, 1, 6, 4], true), ([0, 6, 3, 7, 2, 4, 5, 1], true),
   ([0, 4, 1, 3, 6, 2, 7, 5], false), ([0, 4, 1, 7, 6, 2, 3, 5], false), ([0, 4, 1, 7, 2, 6, 5, 3], true), ([0, 4, 1, 3, 2, 6, 7, 5], true),
   ([0, 4, 5, 7, 6, 2, 3, 1], false), ([0, 4, 3, 5, 2, 6, 1, 7], false), ([0, 4, 3, 5, 6, 2, 7, 1], true), ([0, 4, 5, 7, 2, 6, 3, 1], true),
   ([0, 3, 1, 5, 7, 6, 4, 2], true), ([0, 1, 5, 6, 4, 7, 3, 2], true), ([2, 1, 7, 3, 5, 0, 6, 4], true), ([0, 1, 3, 7, 5, 2, 4, 6], true),
   ([2, 1, 5, 4, 6, 3, 7, 0], true), ([2, 3, 5, 1, 7, 4, 6, 0], true), ([0, 3, 7, 2, 4, 5, 1, 6], true), ([2, 3, 7, 0, 6, 1, 5, 4], true),
   ([1, 5, 3, 7, 0, 6, 4, 2], true), ([0, 4, 2, 6, 7, 5, 3, 1], true), ([3, 7, 5, 1, 2, 0, 6, 4], true), ([2, 6, 4, 0, 5, 3, 1, 7], true),
   ([1, 5, 3, 7, 4, 2, 0, 6], true), ([0, 4, 2, 6, 3, 1, 7, 5], true), ([3, 7, 5, 1, 6, 4, 2, 0], true), ([2, 6, 4, 0, 1, 7, 5, 3], true),
   ([0, 2, 3, 7, 1, 5, 6, 4], false), ([2, 1, 4, 5, 7, 3, 6, 0], true), ([1, 0, 4, 7, 6, 2, 5, 3], true), ([1, 0, 3, 4, 6, 2, 5, 7], true),
   ([0, 2, 1, 5, 6, 4, 7, 3], true), ([0, 3, 2, 7, 1, 5, 4, 6], true), ([0, 3, 7, 6, 1, 5, 4, 2], true), ([3, 2, 5, 6, 0, 4, 7, 1], true),
   ([1, 5, 0, 6, 3, 7, 2, 4], false), ([1, 5, 0, 6, 7, 3, 2, 4], true), ([1, 5, 0, 2, 7, 3, 4, 6], true), ([1, 5, 0, 2, 3, 7, 6, 4], false),
   ([1, 5, 2, 4, 7, 3, 0, 6], false), ([1, 5, 2, 4, 3, 7, 0, 6], true), ([1, 5, 4, 6, 7, 3, 0, 2], true), ([1, 5, 4, 6, 3, 7, 2, 0], false),
   ([3, 0, 2, 6, 4, 5, 7, 1], true), ([1, 0, 4, 3, 5, 2, 6, 7], true), ([1, 2, 4, 0, 6, 3, 5, 7], true), ([1, 0, 6, 2, 4, 7, 5, 3], true),
   ([1, 2, 6, 7, 5, 0, 4, 3], true), ([3, 2, 0, 4, 6, 1, 7, 5], true), ([3, 0, 4, 1, 7, 6, 2, 5], true), ([3, 2, 6, 5, 7, 4, 0, 1], true)]

/-- The place of the entry `(j, α β c, a b g)`. -/
def placeE (j : ZMod 4) (α β c a b g : ZMod 2) : ℕ :=
  j.val * 64 + (α.val * 4 + β.val * 2 + c.val) * 8 + (a.val * 4 + b.val * 2 + g.val)

/-- The entry of the table at the core `E_j`, the row `α β c` and the column `a b g`. -/
def tableRefE (j : ZMod 4) (α β c a b g : ZMod 2) : TableRef := refListE.getD (placeE j α β c a b g) default

/-- The exponents of the phases (PE) with `σ₀ = a x₀ + b x₁ + g x₀ x₁`. -/
def deltaE (α β c a b g : ZMod 2) (x : Fin 8) : ZMod 4 :=
  phaseExp (xb x 0 * xb x 1 + α * xb x 0 + β * xb x 1)
    (xb x 0 * xb x 2 + c * xb x 2 + sigmaZero a b g (xb x 0) (xb x 1))

/-- The witness of the entry. -/
def witnessE (j : ZMod 4) (α β c a b g : ZMod 2) : Witness 8 :=
  ⟨List.ofFn (deltaE α β c a b g), (tableRefE j α β c a b g).word,
    (permListE.getD (placeE j α β c a b g) default).1, (permListE.getD (placeE j α β c a b g) default).2⟩

theorem witnessE_valid : ∀ (j : ZMod 4) (α β c a b g : ZMod 2),
    (witnessE j α β c a b g).Valid (coreKx [j, 1, 2, 2, 0, 0] 8 8) := by
  decide +kernel

theorem tableRefE_known : ∀ (j : ZMod 4) (α β c a b g : ZMod 2), (tableRefE j α β c a b g).IsKnown := by
  decide +kernel

theorem tableRefE_order : ∀ (j : ZMod 4) (α β c a b g : ZMod 2), (tableRefE j α β c a b g).order = 8 := by
  decide +kernel

/-- **The three lists, (i)** (Lemma 50.32 (i)). Let `M` be a matrix of the lemma (`M(o, o) = 1`)
with the core `E_j`, its colours labelled by `σ`, and with the phases (PE) of Lemma 50.31 for the
bits `α, β, c` and `σ₀` with `σ₀(0) = 0`. Then `M` is equivalent to the matrix that the table
names at the core `E_j`, the row `α β c` and the column `a b g` with `σ₀ = a x₀ + b x₁ + g x₀ x₁`;
this is one of the matrices `I` to `V` or one of the 77 matrices. -/
theorem lists_E {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}
    (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) (j : ZMod 4) (σ : Fin 8 ≃ C)
    (hσ : σ 0 = o) (hK : IsLabelledCore M o σ (canonicalCore [j, 1, 2, 2, 0, 0] 8 8))
    (α β c : ZMod 2) (σ₀ : ZMod 2 → ZMod 2 → ZMod 2) (h0 : σ₀ 0 0 = 0)
    (hE : FormE (fun x => M (σ x) o) α β c σ₀) :
    EquivalentHere M (wordMatrix 8
        (tableRefE j α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1)).word) ∧
      (tableRefE j α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1)).IsKnown := by
  refine ⟨?_, tableRefE_known _ _ _ _ _ _ _⟩
  have hs := sigmaZero_of σ₀ h0
  refine equivalentHere_of_witness hM h00 hσ hK (δ := deltaE α β c (σ₀ 1 0) (σ₀ 0 1)
    (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1))
    (w := witnessE j α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1))
    (fun x => ?_) rfl (witnessE_valid _ _ _ _ _ _ _)
  refine (hE x).trans ?_
  rw [phaseOf_eq_cpow, deltaE, ← hs]

/-- Lemma 50.32 (i), in words: the matrix is equivalent to one of the matrices `I` to `V` or to one
of the 77 matrices. -/
theorem lists_E_mem {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C}
    (hM : IsQuaternaryTwinnedHadamard M) (h00 : M o o = 1) (j : ZMod 4) (σ : Fin 8 ≃ C)
    (hσ : σ 0 = o) (hK : IsLabelledCore M o σ (canonicalCore [j, 1, 2, 2, 0, 0] 8 8))
    (α β c : ZMod 2) (σ₀ : ZMod 2 → ZMod 2 → ZMod 2) (h0 : σ₀ 0 0 = 0)
    (hE : FormE (fun x => M (σ x) o) α β c σ₀) :
    (∃ wd ∈ familyWords, EquivalentHere M (wordMatrix 8 wd)) ∨
      ∃ r ∈ rejectedOrbits, r.1 = 8 ∧ EquivalentHere M (wordMatrix 8 r.2) := by
  obtain ⟨heq, hk⟩ := lists_E hM h00 j σ hσ hK α β c σ₀ h0 hE
  set r := tableRefE j α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1)
  rcases TableRef.mem_of_isKnown hk with h | ⟨_, h⟩
  · have h8 : r.order = 8 := by
      have := tableRefE_order j α β c (σ₀ 1 0) (σ₀ 0 1) (σ₀ 0 0 + σ₀ 1 0 + σ₀ 0 1 + σ₀ 1 1)
      exact this
    exact Or.inr ⟨_, h, h8, heq⟩
  · exact Or.inl ⟨_, h, heq⟩

end SymPlGH.Paper.OrderEightSteps
