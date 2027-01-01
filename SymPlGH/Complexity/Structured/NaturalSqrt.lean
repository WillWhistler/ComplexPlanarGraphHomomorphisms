module

public import SymPlGH.Complexity.Structured.NaturalSqrtSearchSemantics

/-!
# Polynomial-time integer square root

The canonical bit word of the radicand is reframed as a physical clock.
Each frame pays for one midpoint test in a binary search.  The candidate
square is printed by natural multiplication, compared with the radicand,
and the next bracket is selected by the standard Boolean selector.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev NaturalSqrt.N := natBitEncoding
open NaturalSqrt
abbrev NaturalSqrt.B := boolBitEncoding
abbrev NaturalSqrt.Pair := prodBitEncoding N N
abbrev NaturalSqrt.State := prodBitEncoding N Pair
abbrev NaturalSqrt.Input := prodBitEncoding State B

/-- One search update assembled from division by two, addition,
multiplication, comparison, and Boolean selection. -/
noncomputable def naturalSqrtSearchStepProgram :
    Program ((ℕ × (ℕ × ℕ)) × Bool)
      (ℕ × (ℕ × ℕ)) Input State := by
  let oldState := projectFirst State B
  let radicand := (projectFirst N Pair).comp oldState
  let bracket := (projectSecond N Pair).comp oldState
  let root := (projectFirst N N).comp bracket
  let power := (projectSecond N N).comp bracket
  let half := divTwo.comp power
  let trial := add.comp (root.fanout half)
  let square := multiplication.comp (trial.fanout trial)
  let exceeds := lessThan.comp (radicand.fanout square)
  let selected := (selectByBool N).comp
    (exceeds.fanout (root.fanout trial))
  exact (radicand.fanout (selected.fanout half)).transport
    naturalSqrtSearchStep
    (by
      rintro ⟨⟨n, ⟨r, p⟩⟩, bit⟩
      by_cases h : n < (r + p / 2) * (r + p / 2)
      · have hnot :
            ¬ (r + p / 2) * (r + p / 2) ≤ n := by omega
        simp [oldState, radicand, bracket, root, power, half,
          trial, square, exceeds, selected,
          naturalSqrtSearchStep, h, hnot]
      · have hle :
            (r + p / 2) * (r + p / 2) ≤ n := by omega
        simp [oldState, radicand, bracket, root, power, half,
          trial, square, exceeds, selected,
          naturalSqrtSearchStep, h, hle])

/-- The program performs one binary-search step for the square root. -/
@[simp] theorem naturalSqrtSearchStepProgram_run
    (input : (ℕ × (ℕ × ℕ)) × Bool) :
    naturalSqrtSearchStepProgram.run input =
      naturalSqrtSearchStep input := rfl

/-- Run the costed search client for one iteration per framed bit. -/
noncomputable def naturalSqrtFoldProgram :
    Program ((ℕ × (ℕ × ℕ)) × List Bool)
      (ℕ × (ℕ × ℕ))
      (inputEncoding State B) State :=
  threadedListFold State B
    naturalSqrtSearchStepProgram 8 1
    naturalSqrtSearch_prefixBound

/-- The program folds the binary-search step over the clock bits. -/
@[simp] theorem naturalSqrtFoldProgram_run
    (input : (ℕ × (ℕ × ℕ)) × List Bool) :
    naturalSqrtFoldProgram.run input =
      foldWords naturalSqrtSearchStep input := rfl

/-- Prepare the initial bracket of width `2^Nat.size n` and its physical
clock from the canonical natural input word. -/
noncomputable def naturalSqrtInputProgram :
    Program ℕ ((ℕ × (ℕ × ℕ)) × List Bool)
      N (inputEncoding State B) := by
  let bits := naturalBitsProgram
  let zero := constant N N 0
  let frames := (mapFramedList (constant B N 0)).comp bits
  let power := geometricPowerFromFramedLength.comp frames
  let initial := (Program.identity N).fanout
    (zero.fanout power)
  exact initial.fanout bits

/-- The program prepares the binary-search state `(n, (0, 2 ^ b))` and the bits of `n`, where `b`
    is its bit length. -/
@[simp] theorem naturalSqrtInputProgram_run (n : ℕ) :
    naturalSqrtInputProgram.run n =
      ((n, (0, 2 ^ (natBitEncoding.encode n).length)),
        natBitEncoding.encode n) := by
  simp [naturalSqrtInputProgram]

/-- Exact integer square root on canonical binary natural inputs, with a
standard-TM2 polynomial-time witness. -/
noncomputable def naturalSqrt :
    Program ℕ ℕ N N :=
  ((projectFirst N N).comp
    ((projectSecond N Pair).comp
      (naturalSqrtFoldProgram.comp
        naturalSqrtInputProgram))).transport
    Nat.sqrt
    (by
      intro n
      have hlength :
          (natBitEncoding.encode n).length = Nat.size n :=
        natBitEncoding_size_eq_natSize n
      simpa [naturalSqrtFoldProgram_run,
        foldWords_eq_stateAfter] using
        naturalSqrtSearch_correct n
          (natBitEncoding.encode n) hlength)

/-- The program computes the integer square root `Nat.sqrt`. -/
@[simp] theorem naturalSqrt_run (n : ℕ) :
    naturalSqrt.run n = Nat.sqrt n := rfl

end SymPlGH.Complexity.Structured
