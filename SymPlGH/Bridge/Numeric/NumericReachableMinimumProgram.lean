module

public import SymPlGH.Bridge.Numeric.NumericParityCoverRawRowsProgram
public import SymPlGH.Source.Fixed.FixedPairingCurveParityCoverInvariant
public import SymPlGH.Algorithm.Pfaffian.NumericOrbitScanProgram
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Costed minimum of a numeric reached row

A threaded framed-list fold starts from an explicit seed and takes the
minimum with every numeric entry. The state can only decrease, so its
binary length never exceeds the seed's binary length. This is the
costed root selector for the physical-curve reachability machine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Algorithm.Pfaffian

abbrev N_numericReachableMinimumProgram := natBitEncoding

/-- One minimum update, reusing the numeric orbit-scan comparator. -/
def numericMinimumStep (input : ℕ × ℕ) : ℕ :=
  min input.1 input.2

/-- The polynomial-time program sending `(first, second)` to `numericMinimumStep (first, second)`. -/
noncomputable def numericMinimumStepProgram :
    Program (ℕ × ℕ) ℕ
      (stepInputEncoding N_numericReachableMinimumProgram N_numericReachableMinimumProgram) N_numericReachableMinimumProgram :=
  numericMinProgram

/-- `numericMinimumStepProgram` computes `numericMinimumStep`. -/
@[simp] theorem numericMinimumStepProgram_run
    (first second : ℕ) :
    numericMinimumStepProgram.run (first, second) =
      numericMinimumStep (first, second) := rfl

/-- The minimum state after any prefix stays below its original seed. -/
theorem numericMinimumPrefix_le
    (seed : ℕ) (entries : List ℕ) :
    stateAfter numericMinimumStep seed entries ≤ seed := by
  induction entries generalizing seed with
  | nil => simp [stateAfter]
  | cons entry rest ih =>
      have htail := ih (min seed entry)
      simp only [stateAfter, List.foldl_cons,
        numericMinimumStep] at htail ⊢
      omega

/-- Linear encoded-state envelope for every prefix of the minimum fold. -/
theorem numericMinimumStep_prefixBound :
    IntermediateStateSizeBound N_numericReachableMinimumProgram N_numericReachableMinimumProgram
      numericMinimumStep (monomialMajorant 1 1) := by
  intro seed entries consumed remaining hsplit
  have hvalue := numericMinimumPrefix_le seed consumed
  have hsize := natBitEncoding_size_mono hvalue
  change N_numericReachableMinimumProgram.size (stateAfter numericMinimumStep seed consumed) ≤
    N_numericReachableMinimumProgram.size seed at hsize
  change N_numericReachableMinimumProgram.size (stateAfter numericMinimumStep seed consumed) ≤
    (monomialMajorant 1 1).eval
      ((inputEncoding N_numericReachableMinimumProgram N_numericReachableMinimumProgram).size (seed, entries))
  simp only [monomialMajorant_eval, one_mul, pow_one,
    inputEncoding, prodBitEncoding_size]
  omega

/-- Standard polynomial-time TM2 minimum over a framed numeric row. -/
noncomputable def numericReachedMinimumProgram :
    Program (ℕ × List ℕ) ℕ
      (inputEncoding N_numericReachableMinimumProgram N_numericReachableMinimumProgram) N_numericReachableMinimumProgram :=
  threadedListFold N_numericReachableMinimumProgram N_numericReachableMinimumProgram numericMinimumStepProgram
    1 1 numericMinimumStep_prefixBound

/-- The minimum program returns the minimum of `seed` and the entries, computed as a left fold of
    `min`. -/
@[simp] theorem numericReachedMinimumProgram_run
    (seed : ℕ) (entries : List ℕ) :
    numericReachedMinimumProgram.run (seed, entries) =
      entries.foldl min seed := rfl

end SymPlGH.Bridge
