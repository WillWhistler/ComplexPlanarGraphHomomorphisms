module

public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Data.Nat.Basic
public import Batteries.Control.Lemmas
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Basic.Logic.Basic

/-!
# Insertion words for adjacent involutive exchanges

The word starting at position `k` moves the last wire to position
`k`. Multiplying by a single exchange at the left yields another
such word with at most one exchange among the preceding wires.
-/

@[expose] public section

namespace SymPlGH.CopyPartition

variable {G : Type*} [Monoid G]

/-- The increasing word with indices in `[k, n)`, written in the
order of multiplication. -/
def insertionWord (r : ℕ → G) (k : ℕ) : ℕ → G
  | 0 => 1
  | n + 1 => if k ≤ n then insertionWord r k n * r n else 1

/-- The insertion word is trivial below the bound. -/
theorem insertionWord_eq_one (r : ℕ → G) {k n : ℕ} (h : n ≤ k) :
    insertionWord r k n = 1 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [insertionWord, ite_eq_right (by omega : ¬ k ≤ n)]

private theorem first_mul_insertionWord (r : ℕ → G) {k n : ℕ} (hk : k < n) :
    r k * insertionWord r (k + 1) n = insertionWord r k n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : k = n
    · subst k
      rw [insertionWord_eq_one r (le_refl _), insertionWord, ite_eq_left (le_refl _),
        insertionWord_eq_one r (le_refl _), mul_one, one_mul]
    · have hkn : k < n := by omega
      rw [insertionWord, ite_eq_left (show k + 1 ≤ n by omega), ← mul_assoc, ih hkn,
        insertionWord, ite_eq_left (Nat.le_of_lt hkn)]

private theorem commute_insertionWord (r : ℕ → G) {x : G} {k n : ℕ}
    (comm : ∀ j, k ≤ j → j < n → Commute x (r j)) :
    Commute x (insertionWord r k n) := by
  induction n with
  | zero => exact Commute.one_right x
  | succ n ih =>
    rw [insertionWord]
    split
    · next hkn =>
      exact (ih (fun j hj hlt => comm j hj (by omega))).mul_right
        (comm n hkn (Nat.lt_succ_self n))
    · exact Commute.one_right x

private theorem exchange_mul_insertionWord_of_lt (r : ℕ → G) {top : ℕ}
    (far : ∀ i j, i + 1 < j → j < top → Commute (r i) (r j))
    (braid : ∀ i, i + 1 < top →
      r i * r (i + 1) * r i = r (i + 1) * r i * r (i + 1))
    {k i n : ℕ} (hki : k < i) (hin : i < n) (hnt : n ≤ top) :
    r i * insertionWord r k n = insertionWord r k n * r (i - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [insertionWord, ite_eq_left (show k ≤ n by omega)]
    by_cases h : i < n
    · rw [← mul_assoc, ih h (by omega), mul_assoc, (far (i - 1) n (by omega) (by omega)).eq,
        ← mul_assoc]
    · have hin' : i = n := by omega
      subst i
      let j := n - 1
      have hstep : j + 1 = n := by dsimp [j]; omega
      have hj : k ≤ j := by dsimp [j]; omega
      have hunfold : insertionWord r k n = insertionWord r k j * r j := by
        calc
          insertionWord r k n = insertionWord r k (j + 1) := congrArg _ hstep.symm
          _ = _ := by rw [insertionWord, ite_eq_left hj]
      have hcomm : Commute (r n) (insertionWord r k j) :=
        commute_insertionWord r (fun a _ hlt => (far a n (by omega) (by omega)).symm)
      have hbraid : r n * r j * r n = r j * r n * r j := by
        simpa only [hstep] using (braid j (by omega)).symm
      rw [hunfold]
      change r n * (insertionWord r k j * r j * r n) =
        insertionWord r k j * r j * r n * r j
      calc
        r n * (insertionWord r k j * r j * r n) =
            (r n * insertionWord r k j) * (r j * r n) := by simp only [mul_assoc]
        _ = insertionWord r k j * (r n * r j * r n) := by
          rw [hcomm.eq]
          simp only [mul_assoc]
        _ = insertionWord r k j * (r j * r n * r j) := by rw [hbraid]
        _ = _ := by simp only [mul_assoc]

/-- Left multiplication by an adjacent exchange changes the insertion
word and leaves at most one exchange among the preceding positions. -/
theorem exchange_mul_insertionWord (r : ℕ → G) {n i k : ℕ}
    (far : ∀ a b, a + 1 < b → b < n → Commute (r a) (r b))
    (braid : ∀ a, a + 1 < n →
      r a * r (a + 1) * r a = r (a + 1) * r a * r (a + 1))
    (involutive : ∀ j, j < n → r j * r j = 1)
    (hi : i < n) (hk : k ≤ n) :
    ∃ l ≤ n, r i * insertionWord r k n = insertionWord r l n ∨
      ∃ j, j + 1 < n ∧ r i * insertionWord r k n = insertionWord r l n * r j := by
  rcases lt_trichotomy (i + 1) k with hfar | hadj | hright
  · exact ⟨k, hk, Or.inr ⟨i, by omega,
      (commute_insertionWord r (fun a ha hlt => far i a (by omega) hlt)).eq⟩⟩
  · exact ⟨i, Nat.le_of_lt hi, Or.inl (hadj ▸ first_mul_insertionWord r hi)⟩
  · rcases eq_or_ne i k with rfl | hne
    · refine ⟨i + 1, by omega, Or.inl ?_⟩
      rw [← first_mul_insertionWord r hi, ← mul_assoc, involutive i hi, one_mul]
    · exact ⟨k, hk, Or.inr ⟨i - 1, by omega,
        exchange_mul_insertionWord_of_lt r far braid (by omega) hi le_rfl⟩⟩

end SymPlGH.CopyPartition
