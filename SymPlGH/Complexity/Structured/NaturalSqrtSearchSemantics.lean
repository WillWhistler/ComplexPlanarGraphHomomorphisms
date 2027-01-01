module

public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.GeometricPowerFromFrames
public import SymPlGH.Complexity.Structured.FramedListMap
public import Mathlib.Data.Nat.Sqrt

/-!
# Binary search for an integer square root

One physically present bit frame pays for one binary-search step.  The state
holds the radicand, a lower bracket for its integer square root, and the
current bracket width.  The client halves that width and tests the midpoint
by squaring it.  This module proves the value of the complete search; the
standard-machine implementation of its client is separate.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

/-- The square-root search ignores the contents of a clock bit; its frame
pays for one halving step. -/
def naturalSqrtSearchStep
    (input : (ℕ × (ℕ × ℕ)) × Bool) : ℕ × (ℕ × ℕ) :=
  let half := input.1.2.2 / 2
  let trial := input.1.2.1 + half
  (input.1.1,
    (if trial * trial ≤ input.1.1 then trial else input.1.2.1,
      half))

/-- A search starting below the integer square root and with a width of
`2^bits.length` ends at the integer square root. -/
theorem naturalSqrtSearch_correct_aux
    (n root : ℕ) (bits : List Bool)
    (hlo : root ≤ Nat.sqrt n)
    (hhi : Nat.sqrt n < root + 2 ^ bits.length) :
    (stateAfter naturalSqrtSearchStep
      (n, (root, 2 ^ bits.length)) bits).2.1 =
        Nat.sqrt n := by
  induction bits generalizing root with
  | nil =>
      simp only [List.length_nil, pow_zero,
        stateAfter_nil] at hhi ⊢
      omega
  | cons bit tail ih =>
      have hhalf :
          2 ^ (tail.length + 1) / 2 =
            2 ^ tail.length := by
        rw [pow_succ]
        omega
      have hwidth :
          2 ^ (bit :: tail).length =
            2 * 2 ^ tail.length := by
        simp [pow_succ, mul_comm]
      rw [hwidth] at hhi
      change
        (stateAfter naturalSqrtSearchStep
          (naturalSqrtSearchStep
            ((n, (root, 2 ^ (bit :: tail).length)), bit))
          tail).2.1 = Nat.sqrt n
      by_cases htrial :
          root + 2 ^ tail.length ≤ Nat.sqrt n
      · have htest :
            (root + 2 ^ tail.length) *
                (root + 2 ^ tail.length) ≤ n :=
          Nat.le_sqrt.mp htrial
        have hupper :
            Nat.sqrt n <
              (root + 2 ^ tail.length) +
                2 ^ tail.length := by omega
        have hstep :
            naturalSqrtSearchStep
              ((n, (root, 2 ^ (bit :: tail).length)), bit) =
                (n, (root + 2 ^ tail.length,
                  2 ^ tail.length)) := by
          simp [naturalSqrtSearchStep, hhalf, htest]
        rw [hstep]
        exact ih (root + 2 ^ tail.length) htrial hupper
      · have htest :
            ¬ (root + 2 ^ tail.length) *
                (root + 2 ^ tail.length) ≤ n := by
          intro hsquare
          exact htrial (Nat.le_sqrt.mpr hsquare)
        have hupper :
            Nat.sqrt n < root + 2 ^ tail.length := by
          omega
        have hstep :
            naturalSqrtSearchStep
              ((n, (root, 2 ^ (bit :: tail).length)), bit) =
                (n, (root, 2 ^ tail.length)) := by
          simp [naturalSqrtSearchStep, hhalf, htest]
        rw [hstep]
        exact ih root hlo hupper

/-- A full clock whose length is the canonical binary size of `n`
suffices to recover its exact integer square root. -/
theorem naturalSqrtSearch_correct
    (n : ℕ) (bits : List Bool)
    (hbits : bits.length = Nat.size n) :
    (stateAfter naturalSqrtSearchStep
      (n, (0, 2 ^ bits.length)) bits).2.1 =
        Nat.sqrt n := by
  apply naturalSqrtSearch_correct_aux
  · exact Nat.zero_le _
  · have hsqrt := Nat.sqrt_le_self n
    have hn := Nat.lt_size_self n
    rw [hbits]
    simpa using lt_of_le_of_lt hsqrt hn

abbrev sqrtStateEncoding :=
  prodBitEncoding natBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)

/-- Every step preserves the radicand and cannot increase the sum of the
lower bracket and its width, even on arbitrary machine states. -/
theorem naturalSqrtSearchStep_bound
    (n root power : ℕ) (bit : Bool) :
    let next := naturalSqrtSearchStep
      ((n, (root, power)), bit)
    next.1 = n ∧
      next.2.1 + next.2.2 ≤ root + power := by
  constructor
  · rfl
  · by_cases htest :
        (root + power / 2) * (root + power / 2) ≤ n
    · simp only [naturalSqrtSearchStep, ite_eq_left htest]
      omega
    · simp only [naturalSqrtSearchStep, ite_eq_right htest]
      omega

/-- The same invariant holds after every prefix of physical clock bits. -/
theorem naturalSqrtSearch_stateAfter_bound
    (n root power : ℕ) (bits : List Bool) :
    let final := stateAfter naturalSqrtSearchStep
      (n, (root, power)) bits
    final.1 = n ∧
      final.2.1 + final.2.2 ≤ root + power := by
  induction bits generalizing root power with
  | nil => simp [stateAfter]
  | cons bit tail ih =>
      let next := naturalSqrtSearchStep
        ((n, (root, power)), bit)
      have hnext := naturalSqrtSearchStep_bound
        n root power bit
      have htail := ih next.2.1 next.2.2
      have hsame : next.1 = n := hnext.1
      change
        (stateAfter naturalSqrtSearchStep next tail).1 = n ∧
          (stateAfter naturalSqrtSearchStep next tail).2.1 +
              (stateAfter naturalSqrtSearchStep next tail).2.2 ≤
            root + power
      rw [← hsame] at htail
      exact ⟨htail.1, le_trans htail.2 hnext.2⟩

/-- The three encoded state components have a uniform linear size bound,
independent of the number of search steps. -/
theorem naturalSqrtSearch_state_size_le
    (n root power : ℕ) (bits : List Bool) :
    sqrtStateEncoding.size
        (stateAfter naturalSqrtSearchStep
          (n, (root, power)) bits) ≤
      5 * sqrtStateEncoding.size
        (n, (root, power)) + 5 := by
  have hbound := naturalSqrtSearch_stateAfter_bound
    n root power bits
  rcases hfinal : stateAfter naturalSqrtSearchStep
      (n, (root, power)) bits with ⟨n', root', power'⟩
  rw [hfinal] at hbound
  change n' = n ∧ root' + power' ≤ root + power at hbound
  have hroot : root' ≤ root + power := by omega
  have hpower : power' ≤ root + power := by omega
  have hrootSize := natBitEncoding_size_mono hroot
  have hpowerSize := natBitEncoding_size_mono hpower
  have hsumSize := natBitEncoding_size_add_le root power
  simp only [sqrtStateEncoding,
    prodBitEncoding_size] at ⊢
  rw [hbound.1]
  omega

/-- The threaded host sees a linear envelope for every prefix state. -/
theorem naturalSqrtSearch_prefixBound :
    IntermediateStateSizeBound
      sqrtStateEncoding boolBitEncoding
      naturalSqrtSearchStep
      (monomialMajorant 8 1) := by
  intro initial entries consumed remaining hsplit
  rcases initial with ⟨n, root, power⟩
  have hstate := naturalSqrtSearch_state_size_le
    n root power consumed
  simp only [monomialMajorant_eval, pow_one,
    inputEncoding, prodBitEncoding_size,
    sqrtStateEncoding] at hstate ⊢
  omega

end SymPlGH.Complexity.Structured
