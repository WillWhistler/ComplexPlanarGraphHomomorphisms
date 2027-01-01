module

public import SymPlGH.Core.KoszulUniformBlockCross

/-!
# Expanding a graded letter into occupied odd mode letters

At each source dart, replace a homogeneous state letter by as many
odd mode letters as its Fock state has occupied modes. When all copies
retain the dart's destination rank, cross-dart Koszul inversions are
unchanged modulo two: their multiplicity is the product of the two
occupation counts, whose parity is the product of the state parities.
Copies of the same dart have equal rank and contribute no inversion.

This is the generic cross-dart bridge. The physical Pfaffian mode order
interleaves the two ends of each wire, so its additional same-edge
phase and chart-order phases are separate statements.
-/

@[expose] public section

namespace SymPlGH.Statement.OddInversions

variable {α : Type}

/-- A letter is odd when its mode count is odd. -/
def modeCountOdd (count : α → ℕ) (a : α) : Bool :=
  decide (count a % 2 = 1)

/-- Replace each letter by as many copies as its mode count. -/
def expandModeLetters (count : α → ℕ) : List α → List α
  | [] => []
  | a :: rest => List.replicate (count a) a ++ expandModeLetters count rest

/-- A repeated letter has zero internal phase. -/
theorem listOddPhase_replicate_const_rank
    (rank : α → ℕ) (a : α) (k : ℕ) :
    listOddPhase (fun _ : α => true) rank (List.replicate k a) = 0 := by
  unfold listOddPhase
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  simp

/-- With all letters odd, the cross phase of `k` copies of `a` against `l` copies of `b` is `k * l`
    mod 2 if `rank a > rank b`, and `0` otherwise. -/
theorem listCrossPhase_replicate_const_odd
    (rank : α → ℕ) (a b : α) (k l : ℕ) :
    listCrossPhase (fun _ : α => true) rank
        (List.replicate k a) (List.replicate l b) =
      if rank a > rank b then ((k * l : ℕ) : ZMod 2) else 0 := by
  simp [listCrossPhase]

/-- A natural number modulo two is the indicator of oddness. -/
theorem natCast_zmod2_eq_odd_indicator (k : ℕ) :
    (k : ZMod 2) = if k % 2 = 1 then 1 else 0 := by
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with heven | hodd
  · have hcast : (k : ZMod 2) = 0 :=
      ZMod.natCast_eq_zero_iff_even.mpr (Nat.even_iff.mpr heven)
    simp [heven, hcast]
  · have hcast : (k : ZMod 2) = 1 :=
      ZMod.natCast_eq_one_iff_odd.mpr (Nat.odd_iff.mpr hodd)
    simp [hodd, hcast]

/-- For single letters `a` and `b` with odd-count parity, the cross phase is `count a * count b`
    modulo two when `a` ranks above `b`, and zero otherwise. -/
theorem listCrossPhase_singleton_countParity
    (count : α → ℕ) (rank : α → ℕ) (a b : α) :
    listCrossPhase (modeCountOdd count) rank [a] [b] =
      if rank a > rank b then
        (((count a * count b : ℕ) : ZMod 2)) else 0 := by
  by_cases hrank : rank a > rank b
  · simp [listCrossPhase, modeCountOdd, hrank,
      Nat.cast_mul, natCast_zmod2_eq_odd_indicator]
    by_cases ha : count a % 2 = 1 <;>
      by_cases hb : count b % 2 = 1 <;> simp [ha, hb]
  · simp [listCrossPhase, modeCountOdd, hrank]

/-- The cross phase of `count a` copies of `a` against the expanded rest equals the cross phase of
    `[a]` against the rest, with odd letters those of odd count. -/
theorem listCrossPhase_expand_head
    (count : α → ℕ) (rank : α → ℕ)
    (a : α) (rest : List α) :
    listCrossPhase (fun _ : α => true) rank
        (List.replicate (count a) a)
        (expandModeLetters count rest) =
      listCrossPhase (modeCountOdd count) rank [a] rest := by
  induction rest with
  | nil =>
      change listCrossPhase (fun _ : α => true) rank
          (List.replicate (count a) a) [] =
        listCrossPhase (modeCountOdd count) rank [a] []
      unfold listCrossPhase
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      simp
  | cons b rest ih =>
      calc
        listCrossPhase (fun _ : α => true) rank
            (List.replicate (count a) a)
            (expandModeLetters count (b :: rest)) =
          listCrossPhase (fun _ : α => true) rank
              (List.replicate (count a) a)
              (List.replicate (count b) b) +
            listCrossPhase (fun _ : α => true) rank
              (List.replicate (count a) a)
              (expandModeLetters count rest) := by
          rw [expandModeLetters, listCrossPhase_append_right]
        _ = listCrossPhase (modeCountOdd count) rank [a] [b] +
              listCrossPhase (modeCountOdd count) rank [a] rest := by
          rw [listCrossPhase_replicate_const_odd,
            listCrossPhase_singleton_countParity, ih]
        _ = listCrossPhase (modeCountOdd count) rank [a] (b :: rest) := by
          rw [show b :: rest = [b] ++ rest by rfl,
            listCrossPhase_append_right]

/-- A single letter has zero internal phase. -/
theorem listOddPhase_singleton
    (odd : α → Bool) (rank : α → ℕ) (a : α) :
    listOddPhase odd rank [a] = 0 := by
  simp [listOddPhase]

/-- Expanding every homogeneous letter into its occupied odd mode
letters preserves the inversion phase modulo two, as long as copies
retain that letter's destination rank. -/
theorem listOddPhase_expandModeLetters
    (count : α → ℕ) (rank : α → ℕ)
    (letters : List α) :
    listOddPhase (fun _ : α => true) rank
        (expandModeLetters count letters) =
      listOddPhase (modeCountOdd count) rank letters := by
  induction letters with
  | nil =>
      change listOddPhase (fun _ : α => true) rank [] =
        listOddPhase (modeCountOdd count) rank []
      unfold listOddPhase
      have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := by
        ext i
        exact Fin.elim0 i
      simp only [List.length_nil, hempty, Finset.sum_empty]
  | cons a rest ih =>
      calc
        listOddPhase (fun _ : α => true) rank
            (expandModeLetters count (a :: rest)) =
          listOddPhase (fun _ : α => true) rank
              (List.replicate (count a) a) +
            listOddPhase (fun _ : α => true) rank
              (expandModeLetters count rest) +
            listCrossPhase (fun _ : α => true) rank
              (List.replicate (count a) a)
              (expandModeLetters count rest) := by
          rw [expandModeLetters, listOddPhase_append]
        _ = listOddPhase (modeCountOdd count) rank [a] +
              listOddPhase (modeCountOdd count) rank rest +
              listCrossPhase (modeCountOdd count) rank [a] rest := by
          rw [listOddPhase_replicate_const_rank, ih,
            listCrossPhase_expand_head, listOddPhase_singleton]
        _ = listOddPhase (modeCountOdd count) rank (a :: rest) := by
          rw [show a :: rest = [a] ++ rest by rfl,
            listOddPhase_append]

end SymPlGH.Statement.OddInversions
